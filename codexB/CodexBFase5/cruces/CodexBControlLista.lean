import CodexBControlConjunto

/- Codex B · La misma comprobación para índices dispersos. -/
namespace CodexBCarriles
open Salidas Reinicios
attribute [local irreducible] T peso iterar R
variable {x d z w M : ℕ} {l : List ℕ}

def digitos : List ℕ → ℕ
  | [] => 0
  | r::rs => r+R*digitos rs

theorem digitos_eq (l : List ℕ) :
    digitos l=junta l.length (fun i=>l[i]?.getD 0) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [digitos,ih,List.length_cons,junta]
    simp only [List.getElem?_cons_zero,Option.getD_some,List.getElem?_cons_succ]

def pruebaLista (l : List ℕ) (M x d z w : ℕ) : Bool :=
  let u := unos l.length
  l.all (fun r=>decide (r≤M)) &&
    lote u d (x*u+digitos l) 0 == (z*u,w*u)

theorem lista (h : 2^d*(x+M)<R) (q : d<R) (a : z<R) (b : w<R)
    (hc : pruebaLista l M x d z w=true) :
    ∀ r∈l, iterar d (x+r)=z ∧ peso d (x+r)=w := by
  rw [pruebaLista,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,unos_eq,digitos_eq] at hc
  obtain ⟨u,v⟩ := hc
  have p : ∀ i<l.length, 2^d*(x+l[i]?.getD 0)<R := by
    intro i hi
    rw [List.getElem?_eq_getElem hi,Option.getD_some]
    apply lt_of_le_of_lt _ h
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add_left (of_decide_eq_true (u _ (List.getElem_mem hi))) x
  have t : x*canales l.length=junta l.length (fun _=>x) := constante _ _
  rw [t,suma] at v
  intro r hr
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hr
  have g := verifica (f:=fun i=>x+l[i]?.getD 0) p q a b v i hi
  rwa [List.getElem?_eq_getElem hi,Option.getD_some,e] at g

end CodexBCarriles
#print axioms CodexBCarriles.lista
