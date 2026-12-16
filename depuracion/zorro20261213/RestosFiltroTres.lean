/- Significado de la verificación y de los dos tamaños de su resultado. -/
import ValidarFiltroTres
import RestosIzquierda
import TablaFiltroTres
namespace FiltroTres
open Salidas ProgresionesVisitante SelectorTres

def candidatos : Nat → Nat → Nat → List Nat
  | 0,n,r => if siempre n r then [] else [r]
  | d+1,n,r => if siempre n r then [] else
      candidatos d (n+1) r ++ candidatos d (n+1) (r+2^n)

def ordinarios (L : List Nat) := (L.filter (fun r => r%16!=14)).length
def especiales (L : List Nat) := (L.filter (fun r => r%16==14)).length

theorem tamanos {d n r x y : Nat} (g : verificar d n r=some (x,y)) :
    ordinarios (candidatos d n r)=x ∧ especiales (candidatos d n r)=y := by
  induction d generalizing n r x y with
  | zero =>
    rw [verificar] at g
    rw [candidatos]
    split at g <;> rename_i e
    · simp at g
      simp [e,ordinarios,especiales,← g.1,← g.2]
    split at g
    · by_cases w : r%16=14 <;> simp [w] at g <;> simp [w,e,ordinarios,especiales,← g.1,← g.2]
    contradiction
  | succ d ih =>
    rw [verificar] at g
    rw [candidatos]
    split at g <;> rename_i e
    · simp at g
      simp [e,ordinarios,especiales,← g.1,← g.2]
    split at g
    · rw [if_neg e]
      cases u : verificar d (n+1) r with
      | none => simp [u,sumarPares] at g
      | some p =>
        cases v : verificar d (n+1) (r+2^n) with
        | none => simp [u,v,sumarPares] at g
        | some q =>
          obtain ⟨a,b⟩ := p
          obtain ⟨c,f⟩ := q
          simp [u,v,sumarPares] at g
          have m := ih u
          have l := ih v
          simp only [ordinarios,especiales,List.filter_append,List.length_append] at m l ⊢
          omega
    contradiction

theorem habil {k n d r x y : Nat} (g : verificar d n r=some (x,y))
    (f : k%2^n=r) (h : permitido k=true) (p : 0<k) :
    (∀ i, n≤i → i≤n+d → siempre i (k%2^i)≠true) ↔
    ∀ i, n≤i → i≤n+d → ¬Reloj k 3 (iterar i (9*k+2)) := by
  refine ⟨?_,fun t i a b w => t i a b (encontrar p rfl w)⟩
  intro t
  induction d generalizing n r x y with
  | zero =>
    have l := t n (Nat.le_refl _) (by omega)
    rw [f] at l
    rw [verificar,if_neg l] at g
    split at g
    · rename_i e
      intro i a b
      rw [show i=n by omega]
      exact evitar h f e
    contradiction
  | succ d ih =>
    have l := t n (Nat.le_refl _) (by omega)
    rw [f] at l
    rw [verificar,if_neg l] at g
    split at g
    · rename_i e
      intro i a b
      by_cases w : i=n
      · rw [w]; exact evitar h f e
      have q : ∀ j, n+1≤j → j≤n+1+d → siempre j (k%2^j)≠true :=
        fun j u v => t j (by omega) (by omega)
      have s : r<2^n := by rw [← f]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      rcases (ExactaIzquierda.hijos s).mpr f with c|c
      · cases u : verificar d (n+1) r with
        | none => simp [u,sumarPares] at g
        | some pair =>
          obtain ⟨a1,b1⟩ := pair
          exact ih u c q i (by omega) (by omega)
      · cases u : verificar d (n+1) (r+2^n) with
        | none =>
          cases j : verificar d (n+1) r <;> simp [u,j,sumarPares] at g
        | some pair =>
          obtain ⟨a1,b1⟩ := pair
          exact ih u c q i (by omega) (by omega)
    contradiction

theorem entra (d n r k : Nat) (p : r<2^n) :
    k ∈ candidatos d n r ↔ k<2^(n+d) ∧ k%2^n=r ∧
        ∀ i, n≤i → i≤n+d → siempre i (k%2^i)≠true := by
  induction d generalizing n r with
  | zero =>
    simp only [candidatos,Nat.add_zero]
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
    rw [candidatos]
    by_cases s : siempre n r=true
    · rw [if_pos s]
      constructor
      · intro t; contradiction
      rintro ⟨_,f,q⟩
      exact False.elim (q n (by omega) (by omega) (by rw [f,s]))
    rw [if_neg s,List.mem_append,ih _ _ g,ih _ _ h,show n+1+d=n+(d+1) by omega]
    constructor
    · rintro (⟨e,f,q⟩|⟨e,f,q⟩)
      · have t := (ExactaIzquierda.hijos (k:=k) p).mp (Or.inl f)
        refine ⟨e,t,?_⟩
        intro i a b
        by_cases w : i=n
        · rw [w,t]; exact s
        exact q i (by omega) b
      · have t := (ExactaIzquierda.hijos (k:=k) p).mp (Or.inr f)
        refine ⟨e,t,?_⟩
        intro i a b
        by_cases w : i=n
        · rw [w,t]; exact s
        exact q i (by omega) b
    rintro ⟨e,f,q⟩
    rcases (ExactaIzquierda.hijos p).mpr f with w|w
    · exact Or.inl ⟨e,w,fun i a b => q i (by omega) b⟩
    · exact Or.inr ⟨e,w,fun i a b => q i (by omega) b⟩

theorem distintos (d n r : Nat) (p : r<2^n) : (candidatos d n r).Nodup := by
  induction d generalizing n r with
  | zero => simp only [candidatos]; split <;> simp
  | succ d ih =>
    have g : r<2^(n+1) := by rw [Nat.pow_succ]; omega
    have h : r+2^n<2^(n+1) := by rw [Nat.pow_succ]; omega
    rw [candidatos]
    split
    · simp
    refine List.nodup_append.mpr ⟨ih _ _ g,ih _ _ h,?_⟩
    intro k e m f t
    subst m
    have a := ((entra _ _ _ _ g).mp e).2.1
    have b := ((entra _ _ _ _ h).mp f).2.1
    omega

def restos := candidatos 20 0 0

theorem inicial (H k : Nat) : k%2^H ∈ candidatos H 0 0 ↔
    ∀ i, 0≤i → i≤0+H → siempre i (k%2^i)≠true := by
  rw [entra H 0 0 _ (by decide)]
  have f := Nat.mod_lt k (Nat.two_pow_pos H)
  simp only [Nat.zero_add,Nat.pow_zero,Nat.mod_one,f,true_and]
  constructor
  · intro t i u v
    have j := t i u v
    rw [Nat.mod_mod_of_dvd k (Nat.pow_dvd_pow 2 v)] at j
    exact j
  intro t i u v
  rw [Nat.mod_mod_of_dvd k (Nat.pow_dvd_pow 2 v)]
  exact t i u v

theorem caracterizacion {k : Nat} (p : 0<k) :
    ¬ContactoX k 20 3 ↔ permitido k=true ∧ k%2^20 ∈ restos := by
  have g := inicial 20 k
  have s := fun h : permitido k=true => habil tabla (k:=k) (Nat.mod_one k) h p
  constructor
  · intro z
    have y := condicion z
    exact ⟨y,g.mpr ((s y).mpr (fun i _ b w => z ⟨i,b,w⟩))⟩
  rintro ⟨h,f⟩ ⟨i,u,v⟩
  exact (s h).mp (g.mp f) i (Nat.zero_le i) u v

theorem inventario : restos.Nodup ∧ ordinarios restos=5222 ∧ especiales restos=5 ∧
    ∀ r ∈ restos, r<2^20 :=
  ⟨distintos 20 0 0 (by decide),(tamanos tabla).1,(tamanos tabla).2,
    fun r t => ((entra 20 0 0 r (by decide)).mp t).1⟩

#print axioms habil
#print axioms caracterizacion
#print axioms inventario
end FiltroTres
