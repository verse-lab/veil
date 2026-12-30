    # lasso_edge receives the packed vertex in rax and the cursor in r11.
    # Preserve all other GPRs across the SysV call, even caller-saved ones.
    .att_syntax prefix
    pushq %rcx
    pushq %rdx
    pushq %rdi
    pushq %rsi
    pushq %r8
    pushq %r9
    pushq %r10
    pushq %r11
    subq $8, %rsp
    movq %rax, %rdi
    movq %r11, %rsi
    call CALLBACK
    addq $8, %rsp
    popq %r11
    popq %r10
    popq %r9
    popq %r8
    popq %rsi
    popq %rdi
    popq %rdx
    popq %rcx
    jmp lasso_resume
    .section .note.GNU-stack,"",@progbits
