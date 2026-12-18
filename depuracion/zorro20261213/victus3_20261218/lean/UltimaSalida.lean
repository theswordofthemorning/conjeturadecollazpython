import Salidas

/-! El centro determina al origen si no lo visita un menor de reloj corto.
Para cada sitio y visitante, las llegadas previas a una caída en L pasos
se inyectan por distancia a la primera caída y por resto ternario. -/
namespace UltimaSalida
open Salidas

inductive Lado where
  | centro | izquierdo | derecho

def sitio : Lado → Nat → Nat
  | .centro, z => z
  | .izquierdo, z => z/3
  | .derecho, z => 3*z+z%3

def visita (n y d : Nat) : Prop := ∃ m, 0 < m ∧ m < n ∧ iterar d m = y

def corto (K n y : Nat) : Prop := ∃ d, d ≤ K ∧ visita n y d

def vivo (t K n : Nat) : Prop := 0 < n ∧ ¬ corto K n (iterar t n)

def primero (n y m d : Nat) : Prop :=
  0 < m ∧ m < n ∧ iterar d m = y ∧ ∀ i, i < d → ¬ visita n y i

def salida (N m e : Nat) : Prop :=
  0 < e ∧ iterar e m < N ∧ ∀ i, 0 < i → i < e → N ≤ iterar i m

theorem minimo (P : Nat → Prop) {d : Nat} (p : P d) :
    ∃ e, P e ∧ ∀ i, i < e → ¬ P i := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h : ∃ i, i < d ∧ P i
    · obtain ⟨i,a,b⟩ := h
      exact ih i a b
    · exact ⟨d,p,fun i a b => h ⟨i,a,b⟩⟩

theorem positivo {n : Nat} (p : 0 < n) (i : Nat) : 0 < iterar i n := by
  induction i generalizing n with
  | zero => exact p
  | succ i ih =>
    apply ih (n := T n)
    unfold T
    split <;> omega

theorem barrera {t K n : Nat} (h : t ≤ K) (v : vivo t K n) :
    ∀ i, i ≤ t → n ≤ iterar i n := by
  intro i a
  apply Nat.le_of_not_gt
  intro b
  apply v.2
  refine ⟨t-i,by omega,iterar i n,positivo v.1 i,by omega,?_⟩
  rw [← sumar, Nat.add_sub_of_le a]

theorem inyectivo {t K n u : Nat} (h : t ≤ K)
    (v : vivo t K n) (w : vivo t K u) (p : iterar t n = iterar t u) : n = u := by
  rcases Nat.lt_trichotomy n u with a | a | a
  · exact False.elim (w.2 ⟨t,h,n,v.1,a,p⟩)
  · exact a
  · exact False.elim (v.2 ⟨t,h,u,w.1,a,p.symm⟩)

theorem alto {n y m d : Nat} (a : primero n y m d) :
    ∀ i, 0 < i → i ≤ d → n ≤ iterar i m := by
  intro i p b
  apply Nat.le_of_not_gt
  intro c
  apply a.2.2.2 (d-i) (by omega)
  refine ⟨iterar i m,positivo a.1 i,by omega,?_⟩
  rw [← sumar, Nat.add_sub_of_le b, a.2.2.1]

theorem alternativa {n y N K L : Nat} (h : N ≤ n)
    (v : ¬ corto K n y) (w : ∃ d, visita n y d) :
    ∃ m d, primero n y m d ∧ d > K ∧
      (∀ i, 0 < i → i ≤ d → N ≤ iterar i m) ∧
      ((∀ i, i ≤ L → N ≤ iterar i y) ∨
      (∃ a, 0 < a ∧ a ≤ L ∧ salida N m (d+a))) := by
  obtain ⟨d,b⟩ := w
  obtain ⟨e,⟨m,u,r,l⟩,s⟩ := minimo (visita n y) b
  have a : primero n y m e := ⟨u,r,l,s⟩
  have dist : K < e := Nat.lt_of_not_ge (fun g => v ⟨e,g,m,u,r,l⟩)
  have c : ∀ i, 0 < i → i ≤ e → N ≤ iterar i m :=
    fun i p j => Nat.le_trans h (alto a i p j)
  refine ⟨m,e,a,dist,c,?_⟩
  by_cases z : ∃ i, i ≤ L ∧ iterar i y < N
  · right
    obtain ⟨i,g,f⟩ := z
    have e1 : 0 < e+i ∧ iterar (e+i) m < N := by
      rw [sumar, l]
      exact ⟨by omega, f⟩
    obtain ⟨b,⟨b1,b2⟩,p⟩ := minimo (fun j => 0 < j ∧ iterar j m < N) e1
    have eb : e < b := Nat.lt_of_not_ge (fun j => (Nat.not_le_of_lt b2) (c b b1 j))
    have bi : b ≤ e+i := Nat.le_of_not_gt (fun j => p (e+i) j e1)
    refine ⟨b-e,by omega,by omega,?_⟩
    rw [Nat.add_sub_of_le (Nat.le_of_lt eb)]
    exact ⟨b1,b2,fun j u1 u2 => Nat.le_of_not_gt (fun k => p j u2 ⟨u1,k⟩)⟩
  · exact .inl fun i g => Nat.le_of_not_gt (fun f => z ⟨i,g,f⟩)

theorem unica {N m a b : Nat} (h : salida N m a) (k : salida N m b) : a = b := by
  rcases Nat.lt_trichotomy a b with g | g | g
  · exact False.elim ((Nat.not_le_of_lt h.2.1) (k.2.2 a h.1 g))
  · exact g
  · exact False.elim ((Nat.not_le_of_lt k.2.1) (h.2.2 b k.1 g))

theorem etiqueta {t K N m a d f n u : Nat} {s : Lado}
    (h : t ≤ K) (v : vivo t K n) (w : vivo t K u)
    (p : iterar d m = sitio s (iterar t n)) (q : iterar f m = sitio s (iterar t u))
    (r : salida N m (d+a)) (l : salida N m (f+a))
    (b : iterar t n % 3 = iterar t u % 3) : n = u := by
  have g : d = f := Nat.add_right_cancel (unica r l)
  subst f
  apply inyectivo h v w
  cases s <;> simp only [sitio] at p q <;> omega

#print axioms barrera
#print axioms inyectivo
#print axioms alternativa
#print axioms etiqueta
end UltimaSalida
