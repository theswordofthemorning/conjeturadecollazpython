/- Basta H en una sola progresión. Las tablas usan el verificador de Ratón. -/
import DescensoRamas

namespace UnaClase
open Copa Banda
set_option maxHeartbeats 1500000

def Todas := ∀ n, 0<n → Llega n
def Hip (m r : Nat) := ∀ u, 0<u → u%m=r → Une u (2*u)
def permite (m r : Nat) (p : Ramas.Afin) : Bool := p.1%m == 0 && p.2%m == r
def Familia (m r a b : Nat) := ∀ v, 1<a*v+b → Hip m r → Ramas.Cae (a*v+b)

theorem aceptar {m r : Nat} (h : Hip m r) (v : Nat) : Ramas.Acepta (permite m r) v := by
  intro p hp e
  simp only [permite,Bool.and_eq_true,beq_iff_eq] at e
  apply h _ (by unfold Ramas.valor; omega)
  have d : m ∣ p.1*v := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero e.1) (Nat.dvd_mul_right _ v)
  rw [Ramas.valor,Nat.add_mod,Nat.mod_eq_zero_of_dvd d,Nat.zero_add,Nat.mod_mod,e.2]

theorem cert {m r a b : Nat} (z : Ramas.Afin) (qs : List Ramas.Afin)
    (e : Ramas.valido (permite m r) (a,b) z qs=true)
    (p : 0<z.2 ∧ z.1≤a ∧ (z.2<b ∨ (z.2=b ∧ b=1 ∧ z.1<a))) :
    Familia m r a b := by
  intro v hv h
  refine ⟨Ramas.valor z v,?_,?_,Ramas.encadenar (a,b) z v qs (aceptar h v) e⟩
  · unfold Ramas.valor
    omega
  · unfold Ramas.valor
    have := Nat.mul_le_mul_right v p.2.1
    rcases p.2.2 with l|⟨l,w,k⟩
    · omega
    · have u : 0<v := Nat.pos_of_ne_zero (by intro j; rw [j,Nat.mul_zero] at hv; omega)
      have := Nat.mul_lt_mul_of_pos_right k u
      omega

theorem partir {m r a b : Nat} (l : Familia m r (2*a) b) (u : Familia m r (2*a) (b+a)) :
    Familia m r a b := by
  intro v hv h
  rcases Ramas.ramas_paridad a b v with e|e <;> rw [e] at hv ⊢
  · exact l _ hv h
  · exact u _ hv h

theorem reunion (h : Todas) {x y : Nat} (hx : 0<x) (hy : 0<y) : Junta x y := by
  obtain ⟨i,u⟩ := h x hx
  obtain ⟨j,v⟩ := h y hy
  exact ⟨i,j,u.trans v.symm⟩

theorem cerrar {m r : Nat} (hm : 0<m)
    (ramas : ∀ b, 0<b → b≤m → Familia m r m b) : Todas ↔ Hip m r := by
  constructor
  · intro h q hq _
    exact reunion h (by omega) (by omega)
  intro h
  have ht : ∀ n, 0<n → Une n 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases he : n=1
      · rw [he]; exact identidad _
      let b := (n-1)%m+1
      have h1 := Nat.mod_lt (n-1) hm
      have e : m*((n-1)/m)+b=n := by
        unfold b
        have := Nat.mod_add_div (n-1) m
        omega
      have c := ramas b (by unfold b; omega) (by unfold b; omega)
        ((n-1)/m) (by omega) h
      rw [e] at c
      obtain ⟨y,hy,hl,hg⟩ := c
      exact hg.encadena (ih y hl hy)
  intro n hn
  apply Banda.hasta hn _ n hn (by omega)
  exact fun k hk _ => (ht k (by omega)).encadena (ht (2*k) (by omega)).inv

#print axioms cert
#print axioms cerrar
end UnaClase
