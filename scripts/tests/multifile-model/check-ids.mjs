import { readFileSync } from 'node:fs'
import { notStrictEqual } from 'node:assert'

const [first, second] = JSON.parse(readFileSync(0, 'utf8'))
notStrictEqual(first.exception_id, second.exception_id, 'assertion IDs must stay distinct in JSON consumers')
