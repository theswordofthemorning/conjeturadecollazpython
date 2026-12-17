/- Lista sin repeticiones de exactamente los residuos sin marca. -/
import ContarIzquierda
namespace ExactaIzquierda
open CribaIzquierda

theorem hijos {k n r : Nat} (p : r<2^n) :
    (k%2^(n+1)=r ∨ k%2^(n+1)=r+2^n) ↔ k%2^n=r := by
  rw [Nat.pow_succ,Nat.mod_mul]
  have g := Nat.mod_lt k (Nat.two_pow_pos n)
  rcases Nat.mod_two_eq_zero_or_one (k/2^n) with h|h <;> rw [h] <;> simp <;> omega

theorem entra (d n r k : Nat) (p : r<2^n) :
    k ∈ libres d n r ↔ k<2^(n+d) ∧ k%2^n=r ∧
        ∀ i, n≤i → i≤n+d → buena i (k%2^i)≠true := by
  induction d generalizing n r with
  | zero =>
    simp only [libres,Nat.add_zero]
    constructor
    · intro h
      split at h
      · contradiction
      rename_i s
      have q : k=r := List.mem_singleton.mp h
      subst k
      refine ⟨p,Nat.mod_eq_of_lt p,?_⟩
      intro i g u
      rw [show i=n by omega,Nat.mod_eq_of_lt p]
      exact s
    rintro ⟨e,t,u⟩
    have a := u n (Nat.le_refl _) (Nat.le_refl _)
    rw [t] at a
    rw [if_neg a]
    rw [Nat.mod_eq_of_lt e] at t
    exact List.mem_singleton.mpr t
  | succ d ih =>
    have g : r<2^(n+1) := by rw [Nat.pow_succ]; omega
    have h : r+2^n<2^(n+1) := by rw [Nat.pow_succ]; omega
    rw [libres]
    by_cases s : buena n r=true
    · rw [if_pos s]
      constructor
      · intro t; contradiction
      rintro ⟨_,f,q⟩
      exact False.elim (q n (by omega) (by omega) (by rw [f,s]))
    rw [if_neg s,List.mem_append,ih _ _ g,ih _ _ h,show n+1+d=n+(d+1) by omega]
    constructor
    · rintro (⟨e,f,q⟩|⟨e,f,q⟩)
      · have t := (hijos (k:=k) p).mp (Or.inl f)
        refine ⟨e,t,?_⟩
        intro i a b
        by_cases w : i=n
        · rw [w,t]; exact s
        exact q i (by omega) b
      · have t := (hijos (k:=k) p).mp (Or.inr f)
        refine ⟨e,t,?_⟩
        intro i a b
        by_cases w : i=n
        · rw [w,t]; exact s
        exact q i (by omega) b
    rintro ⟨e,f,q⟩
    rcases (hijos p).mpr f with w|w
    · exact Or.inl ⟨e,w,fun i a b => q i (by omega) b⟩
    · exact Or.inr ⟨e,w,fun i a b => q i (by omega) b⟩

theorem distintos (d n r : Nat) (p : r<2^n) : (libres d n r).Nodup := by
  induction d generalizing n r with
  | zero => simp only [libres]; split <;> simp
  | succ d ih =>
    have g : r<2^(n+1) := by rw [Nat.pow_succ]; omega
    have h : r+2^n<2^(n+1) := by rw [Nat.pow_succ]; omega
    rw [libres]
    split
    · simp
    refine List.nodup_append.mpr ⟨ih _ _ g,ih _ _ h,?_⟩
    intro k e m f t
    subst m
    have a := ((entra _ _ _ _ g).mp e).2.1
    have b := ((entra _ _ _ _ h).mp f).2.1
    omega

def restos := libres 20 0 0

theorem desdeCero (H k : Nat) :
    k ∈ libres H 0 0 ↔ k<2^H ∧ ¬Marca k H := by
  rw [entra H 0 0 k (by decide)]
  simp only [Nat.zero_add,Nat.pow_zero,Nat.mod_one,true_and]
  constructor
  · rintro ⟨g,q⟩
    exact ⟨g,fun ⟨i,_,e,f⟩ => q i (Nat.zero_le _) e f⟩
  rintro ⟨g,q⟩
  refine ⟨g,?_⟩
  intro i _ e f
  by_cases a : i=0
  · subst i
    rw [Nat.pow_zero,Nat.mod_one] at f
    exact (by decide : buena 0 0≠true) f
  exact q ⟨i,by omega,e,f⟩

theorem inventario : restos.Nodup ∧ restos.length=5385 ∧
    ∀ k, k ∈ restos ↔ k<2^20 ∧ ¬Marca k 20 :=
  ⟨distintos 20 0 0 (by decide), (longitud 20 0 0).trans cantidad, desdeCero 20⟩

theorem caracterizacion {k : Nat} (p : 0<k) :
    ¬Visita k 20 ↔ k%9≠2 ∧ k%2^20 ∈ restos := by
  have h := Nat.mod_lt k (Nat.two_pow_pos 20)
  have w := inventario.2.2 (k%2^20)
  constructor
  · intro s
    have u := mt (exacta p).mpr s
    exact ⟨fun v => u (Or.inl v),w.mpr ⟨h,fun v => u (Or.inr v)⟩⟩
  rintro ⟨g,t⟩ v
  exact ((exacta p).mp v).elim g (w.mp t).2

#print axioms inventario
#print axioms caracterizacion
end ExactaIzquierda
