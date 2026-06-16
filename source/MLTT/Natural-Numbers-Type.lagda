\begin{code}

{-# OPTIONS --safe #-}

module MLTT.Natural-Numbers-Type where

data ℕ : Type₀  where
 zero : ℕ
 succ : ℕ → ℕ

{-# BUILTIN NATURAL ℕ #-}

\end{code}
