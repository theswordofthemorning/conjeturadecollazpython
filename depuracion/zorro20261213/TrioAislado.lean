/- Un conjunto cerrado de tres prefijos excluye cualquier éxito anterior.
   Se verifica el aislamiento en el último plazo, sin requerir conexión de
   los tres prefijos en los plazos más cortos. -/
import CincoContactos
import EntradaDirecta
namespace TrioAislado
open Salidas GrafoAnteriores RaicesGrafo

def Compatible (l a b : Nat) := a=b ∨ Lado l b
def Dentro (l a H z : Nat) := ∃ b i, Compatible l a b ∧ i≤H ∧ iterar i b=z
def Externo (k l a b : Nat) := ∃ m, m≤k ∧ m≠l ∧ Lado m b ∧ (m<k ∨ a≠b)

def ajeno (k l a u : Nat) : Bool :=
    (u%9!=2 || u>9*k+2 || u==9*l+2 || (u==a && u==9*k+2)) &&
    (u%81!=20 || u>81*k+20 || u==81*l+20 || (u==a && u==81*k+20))

def libre (k l a : Nat) : Nat → Nat → Bool
  | 0,z => ajeno k l a z
  | d+1,z => z%3==0 || (3^(d+1)*(81*k+21)<2^(d+1)*(z+1)) ||
     (ajeno k l a z && libre k l a d (2*z) &&
       (z%3!=2 || libre k l a d ((2*z-1)/3)))

-- Al comprobar el prefijo, la rama de la que acabamos de venir ya se verificó.
def siguiente (k l a H w : Nat) : Bool :=
  let z := T w
  9*k+2<12*(z+1) && ajeno k l a z &&
    (2*z==w || libre k l a (H-1) (2*z)) &&
    (z%3!=2 || (2*z-1)/3==w || libre k l a (H-1) ((2*z-1)/3))

def completo (k l a H b : Nat) : Bool :=
  9*k+2<12*(b+1) && libre k l a H b &&
    (List.range H).all (fun i => siguiente k l a H (iterar i b))

def tres (k l a H : Nat) : Bool :=
  completo k l a H a && completo k l a H (9*l+2) && completo k l a H (81*l+20)

theorem descartar {k l a u : Nat} (h : ajeno k l a u=true) (e : Externo k l a u) :
    False := by
  simp only [ajeno,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    bne_iff_ne] at h
  obtain ⟨m,g,f,t,p⟩ := e
  unfold Lado at t
  omega

theorem residuo {k l a u : Nat} (e : Externo k l a u) (j : Nat) : iterar j u%3≠0 := by
  induction j with
  | zero =>
    obtain ⟨_,_,_,p,_⟩ := e
    unfold Lado at p
    change u%3≠0
    omega
  | succ j ih =>
    rw [sumar j 1]
    change T (iterar j u)%3≠0
    unfold T
    split <;> omega

theorem sinEntrada {k l a u d z j : Nat} (h : libre k l a d z=true)
    (e : Externo k l a u) (g : j≤d) : iterar j u≠z := by
  induction d generalizing j z with
  | zero =>
    rw [show j=0 by omega]
    intro t
    exact descartar h (by rw [← t]; exact e)
  | succ d ih =>
    simp only [libre,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,
      beq_iff_eq] at h
    rcases h with (m|tope)|⟨⟨p,q⟩,r⟩
    · intro t
      exact residuo e j (t ▸ m)
    · have v : u+1≤81*k+21 := by
        obtain ⟨m,b,_,c,_⟩ := e
        unfold Lado at c
        omega
      obtain ⟨n,w⟩ := Nat.exists_eq_add_of_le g
      have f := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) n) (EntradaDirecta.cota j u)
      rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add,Nat.add_comm n j,← w] at f
      intro t
      rw [t] at f
      exact Nat.not_le_of_gt tope (Nat.le_trans f (Nat.mul_le_mul_left _ v))
    cases j with
    | zero =>
      intro t
      exact descartar p (by rw [← t]; exact e)
    | succ j =>
      intro t
      rw [sumar j 1] at t
      change T (iterar j u)=z at t
      unfold T at t
      split at t
      · exact ih q (j:=j) (by omega) (by omega)
      · exact ih (r.resolve_left (by omega)) (j:=j) (by omega) (by omega)

def Bloque (k l a H : Nat) := ∀ z, Dentro l a H z →
    9*k+2<12*(z+1) ∧ ∀ u j, Externo k l a u → j≤H → iterar j u≠z

theorem verificar {k l a H : Nat} (h : tres k l a H=true) : Bloque k l a H := by
  simp only [tres,Bool.and_eq_true] at h
  rintro z ⟨b,i,f,g,rfl⟩
  have w : completo k l a H b=true := by
    rcases f with rfl|rfl|rfl
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  simp only [completo,Bool.and_eq_true,decide_eq_true_eq] at w
  induction i with
  | zero => exact ⟨w.1.1,fun _ _ e g => sinEntrada w.1.2 e g⟩
  | succ i ih =>
    have v := List.all_eq_true.mp w.2 i (List.mem_range.mpr g)
    simp only [siguiente,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
       bne_iff_ne] at v
    rw [sumar i 1]
    refine ⟨v.1.1.1,?_⟩
    intro u j e t r
    change iterar j u=T (iterar i b) at r
    cases j with
    | zero =>
      exact descartar v.1.1.2 (by rw [← r]; exact e)
    | succ j =>
      have pre : iterar j u≠iterar i b := (ih (by omega)).2 u j e (by omega)
      rw [sumar j 1] at r
      change T (iterar j u)=T (iterar i b) at r
      generalize T (iterar i b)=z at r v
      unfold T at r
      split at r
      · exact sinEntrada (v.1.2.resolve_left (by omega)) e (j:=j) (by omega) (by omega)
      · exact sinEntrada (v.2.resolve_left (by omega)) e (j:=j) (by omega) (by omega)

theorem invariante {k l a H h z w : Nat} (p : Bloque k l a H) (q : h≤H)
    (e : Conecta k h z w) : Dentro l a H z ↔ Dentro l a H w := by
  have f : ∀ b, Externo k l a b → ∀ i, i≤H → ¬Dentro l a H (iterar i b) :=
    fun b t i g r => (p _ r).2 b i t g rfl
  induction e with
  | @tramo m i b u v w =>
    by_cases t : m=l ∨ (m=k ∧ a=b)
    · have g : Compatible l a b := by
        rcases t with rfl|⟨_,t⟩
        · exact Or.inr w
        · exact Or.inl t
      exact iff_of_true ⟨b,0,g,Nat.zero_le H,rfl⟩ ⟨b,i,g,by omega,rfl⟩
    have t1 : Externo k l a b := ⟨m,u,by omega,w,by omega⟩
    exact iff_of_false (f b t1 0 (by omega)) (f b t1 i (by omega))
  | @previo m u =>
    by_cases b : m=l
    · subst m
      exact iff_of_true ⟨_,0,Or.inr (Or.inl rfl),Nat.zero_le H,rfl⟩
        ⟨_,0,Or.inr (Or.inr rfl),Nat.zero_le H,rfl⟩
    exact iff_of_false (f _ ⟨m,by omega,b,Or.inl rfl,Or.inl u⟩ 0 (by omega))
      (f _ ⟨m,by omega,b,Or.inr rfl,Or.inl u⟩ 0 (by omega))
  | invertir _ ih => exact ih.symm
  | sumar _ _ ih ij => exact ih.trans ij

theorem pendiente {k l a b H h : Nat} (p : tres k l a H=true) (q : h≤H)
    (g : l<k) (t : Lado k b) (n : a≠b) : ¬Conecta k h a b ∧ ¬BajoEnRed k h a := by
  have d : Dentro l a H a := ⟨a,0,Or.inl rfl, Nat.zero_le H,rfl⟩
  have s := verificar p
  constructor
  · intro j
    have e := (invariante s q j).mp d
    exact (s b e).2 b 0 ⟨k,Nat.le_refl _,by omega,t,Or.inr n⟩ (Nat.zero_le H) rfl
  · rintro ⟨z,e,_,u⟩
    exact Nat.not_le_of_gt (s z ((invariante s q e).mp d)).1 u

#print axioms verificar
#print axioms invariante
#print axioms pendiente
end TrioAislado
