"""按项目的版本锁定检查本机 Mathlib，仅写入 .lake 下的 Lake 本地配置。"""
import argparse
import json
from pathlib import Path
import subprocess


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", nargs="?", type=Path, default=Path.cwd(),
                        help="含 lake-manifest.json 的项目，默认为当前目录")
    parser.add_argument("--source", type=Path, default=Path.home() / "Mathlib/v4.36.0-rc2")
    parser.add_argument("--check", action="store_true", help="只检查已有配置")
    args = parser.parse_args()
    project, source = args.project.resolve(), args.source.resolve()
    require(project != source, "请指定使用 Mathlib 的项目，不要选择公共库自身。")
    for folder in (project, source):
        for file in ("lean-toolchain", "lake-manifest.json"):
            require((folder / file).is_file(), f"找不到 {folder / file}")
    tool = (project / "lean-toolchain").read_text().strip()
    require(tool == (source / "lean-toolchain").read_text().strip()
            == "leanprover/lean4:v4.36.0-rc2", "Lean 工具链不匹配，请使用独立环境。")
    require((source / ".lake/build/lib/lean/Mathlib.olean").is_file(),
            "公共库缺少 Mathlib.olean，请先准备编译缓存。")
    lock = json.loads((project / "lake-manifest.json").read_text())
    deps = json.loads((source / "lake-manifest.json").read_text())["packages"]
    expected = {e["name"]: e["rev"] for e in deps}
    expected["mathlib"] = "9d581dfff2e41de989072ea63abf3daf69311520"
    packages = []
    for entry in lock["packages"]:
        name = entry["name"]
        if name not in expected:
            continue
        folder = source if name == "mathlib" else source / ".lake/packages" / name
        require(entry["type"] == "git" and entry["rev"] == expected[name]
                and not entry.get("subDir"), f"{name} 的依赖来源或版本不同，停止接入。")
        require((folder / ".git").exists(), f"找不到 {folder} 的 Git 仓库。")
        def git(*cmd):
            return subprocess.check_output(["git", "-C", str(folder), *cmd], text=True).strip()
        require(git("rev-parse", "HEAD") == expected[name], f"{name} 的源码版本不符。")
        require(not git("status", "--porcelain", "--untracked-files=no"),
                f"{name} 有未提交的源码修改。")
        item = {key: entry[key] for key in ("name", "scope", "inherited", "configFile", "manifestFile")}
        item.update(type="path", dir=str(folder), copy=False)
        packages.append(item)
    require({p["name"] for p in packages} == set(expected), "项目锁文件未包含完整的 Mathlib 依赖。")
    config = {"version": lock["version"], "packages": packages}
    target = project / ".lake/package-overrides.json"
    if target.exists():
        require(json.loads(target.read_text()) == config, f"保留已有的不同配置，请先核对 {target}")
    else:
        require(not args.check, f"尚未接入，缺少 {target}")
        target.parent.mkdir(exist_ok=True)
        with target.open("x", encoding="utf-8") as out:
            out.write(json.dumps(config, indent=2, ensure_ascii=False) + "\n")
    print(f"已核对 {len(packages)} 个包。{project.name} 使用 {source}")


if __name__ == "__main__":
    main()
