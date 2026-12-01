# SPDX-FileCopyrightText: Copyright (c) 2023-2025 NVIDIA CORPORATION & AFFILIATES. All rights reserved.
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
# http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

from .testcase import *

def cfg_content():
    return R"""
\* CONFIG

SPECIFICATION
    Spec

CHECK_DEADLOCK TRUE

INVARIANT Inv
PROPERTY Prop
"""

def make_case(condition):
    name = 'AnomalousSpec'
    model = PlainFileModel(name, cfg_content = cfg_content(), cmd_options = ['-workers', '2'])
    case = AnomalousConditionCase(model, condition)
    return case

# Create test cases for anomalous conditions
def anomalous_cases(conditions):
    return [make_case(condition) for condition in conditions]
