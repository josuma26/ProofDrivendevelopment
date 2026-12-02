# Proof-Driven Developemnt
How to safely and confidently develop sofrware , focusing solely on the system's interaction surface, not the AI generated slop.

## Background
The field of formal verification focuses on developing techniques to write a formal, precise specification of what correct software _is_, and to mathematically proive implementations against these specifications. These methods provide complete certantu that arbitrarily complex code behaves exactly as stated. Historically, these ideas have been relegated to high stakes applications such as space travel, medical devices; where bugs result in catastrophic conseuences such as loss of live. Proving is hard and tedious. Changes to the design quickly invalidate specifications and implementation changes invalidate proofs. Commercialsoftware development has been limited to relying on manual human reviews, unit and integration tests, one-box deployments, and sever other useful but incoplete techniques to identify, reduce, and mitigate bugs.

## Artificial Intelligence
The advent of artificial intelligence has changed this panorama in to ways
1. More code is written than can be properly understood by human maintainters. 
2. Defining mathematical specifications and writing proofs has become cheaper with the aid of AI agents.

Large-scale software development is facing a new set of challenges: humans have lost the intuition needed to properly maintain their code bases, and "vibe coders" are left with large, unmanageable, AI slop code bases with misunderstood behavior.

Agents can reactively identify, diagnoses, and fix bugs but this approach does not meet the high bar we should hold against state-of-the-art developments.

## Forgetting about code
The current status quo is for AI agents to write code, and for humans to blindly approve it. We propose to lean into this approach by providing a mechanism that moves trust away from the code itself and to a rigourous specification. Our approach is to derive a formal specification based on plain (but hopefully precise!) english and to then prove the implementation satisifes this specification. Concretely, given a design document(s) we generate a set of LEAN programs that server as a validation artifact for that code base. This approach also enhances system security since the design can express security policies such as "unauthenticated user may never X" as well as correctness properties "we will never refund more than $Y"
