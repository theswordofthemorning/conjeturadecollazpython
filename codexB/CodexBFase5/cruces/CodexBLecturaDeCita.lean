import CodexBMinimoPorDescenso

/- Codex B · Un prefijo de la imagen T^j identifica el resto de
   partida módulo 9·2^j. El lector sólo consulta tritos del destino.
   Una lectura que termina antes del límite no cambia al prolongarla. -/
namespace CodexBLecturaDeCita
open Salidas (T iterar)
open Reinicios (peso)
open CodexBResiduoTrazo
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r g a b j h x y z n w i : ℕ}

inductive Arbol where
  | vacio
  | fin (r p : ℕ)
  | nodo (cero uno dos : Arbol)
open Arbol

def lee : Arbol → ℕ → ℕ → Option (ℕ × ℕ)
  | vacio,_,_ => none
  | fin r p,_,_ => some (r,p)
  | nodo _ _ _,_,0 => none
  | nodo d e f,g,h+1 => bif g%3 == 0 then lee d (g/3) h
    else bif g%3 == 1 then lee e (g/3) h else lee f (g/3) h

theorem prolonga {t : Arbol} (u : h≤n) (q : x ≡ y [MOD 3^h])
    (v : lee t x h=some (r,w)) : lee t y n=some (r,w) := by
  induction t generalizing h n x y with
  | vacio => simp only [lee,reduceCtorEq] at v
  | fin a b => simpa only [lee] using v
  | nodo d e f hd he hf =>
    cases h with
    | zero => simp only [lee,reduceCtorEq] at v
    | succ h =>
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
      rw [pow_succ'] at q
      have p := q.of_dvd (dvd_mul_right _ _)
      have a : x%3=y%3 := p
      have b : x/3 ≡ y/3 [MOD 3^h] := by
        unfold Nat.ModEq at *
        rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,q]
      rw [lee,a] at v
      rw [lee]
      have l : h≤m := by omega
      cases e₀ : (y%3 == 0) <;> rw [e₀] at v
      · cases e₁ : (y%3 == 1) <;> rw [e₁] at v
        · exact hf l b v
        exact he l b v
      exact hd l b v

def valida (t : Arbol) (j r : ℕ) : Bool :=
  let w := peso j r
  let g := iterar j r
  lee t g (2+w) == some (r,w)

theorem acertada {t : Arbol} (q : x%modulo j 2=r) (l : j≤10)
    (v : valida t j r=true) (e : iterar j x ≡ g [MOD 3^(2+peso j r)]) :
    lee t g 12=some (r,peso j r) := by
  have p := CodexBTrazo.cota j r
  have h : r<modulo j 2 := q ▸ Nat.mod_lt x (by unfold modulo;positivity)
  obtain ⟨_,f⟩ := expresa h q
  apply prolonga (h:=2+peso j r) (by omega) (f.symm.trans e)
  simpa only [valida,beq_iff_eq] using v

end CodexBLecturaDeCita
#print axioms CodexBLecturaDeCita.prolonga
#print axioms CodexBLecturaDeCita.acertada
