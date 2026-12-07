#!/usr/bin/env bash
set -euo pipefail

# Bazel commands may also update MODULE.bazel.lock.

# Regenerate requirements_lock_3_10.txt.
bazel run --@@rules_python+//python/config_settings:python_version=3.10 //:requirements_3_10.update
# Regenerate requirements_lock_3_11.txt.
bazel run --@@rules_python+//python/config_settings:python_version=3.11 //:requirements_3_11.update
# Regenerate requirements_lock_3_12.txt.
bazel run --@@rules_python+//python/config_settings:python_version=3.12 //:requirements_3_12.update

# Regenerate tools/sphinx/requirements_3_10.txt.
bazel run --@@rules_python+//python/config_settings:python_version=3.10 //tools/sphinx:requirements_3_10.update
# Regenerate tools/sphinx/requirements_3_11.txt.
bazel run --@@rules_python+//python/config_settings:python_version=3.11 //tools/sphinx:requirements_3_11.update
# Regenerate tools/sphinx/requirements_3_12.txt.
bazel run --@@rules_python+//python/config_settings:python_version=3.12 //tools/sphinx:requirements_3_12.update

# Regenerate requirements_dev_lock.txt.
bazel run //:requirements_dev.update

# Refresh MODULE.bazel.lock.
bazel mod deps --lockfile_mode=update

# Test with each configured Python version
bazel test --@@rules_python+//python/config_settings:python_version=3.10 //tests-unit:unit_tests //tests-system:fast
bazel test --@@rules_python+//python/config_settings:python_version=3.11 //tests-unit:unit_tests //tests-system:fast
bazel test --@@rules_python+//python/config_settings:python_version=3.12 //tests-unit:unit_tests //tests-system:fast

# Check lockfile consistency
bazel mod deps --lockfile_mode=error
