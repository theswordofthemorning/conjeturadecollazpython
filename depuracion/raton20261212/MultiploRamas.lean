/- Verificar descensos de g(n)=[2n−1] con H sólo en múltiplos de M. -/
import DescensoRamas

namespace Multiplo
open Banda Copa Ramas

def Hip (M : Nat) := ∀ a, 0<a → M ∣ a → Une a (2*a)
def Saltos (M : Nat) := ∀ x, 0<x → 3*M ∣ 4*x+1 → Acierto x

theorem suficientes {M : Nat} (hm : M%2=1) (h : Saltos M) : Hip M := by
  rintro a ha ⟨b,rfl⟩
  obtain ⟨k,v,hv,ho⟩ := SaltoTrece.descomponer b (Nat.pos_of_ne_zero
    (by intro hb; rw [hb,Nat.mul_zero] at ha; omega))
  rw [hv,Nat.mul_left_comm M] at ha ⊢
  let m := 3^k*(M*v)
  have h1 : m%2=1 := by
    unfold m
    rw [Nat.mul_mod,Nat.pow_mod,Nat.mul_mod M,hm,ho]
    simp
  have h2 : Une m (2*m) := by
    apply comun m h1
    intro hr i _
    have hl := lugar m i hr
    have he : 4*(9^i*(3*m)/4)+1=9^i*(3*m) := by omega
    apply h _ (by omega)
    rw [he]
    have hd : M ∣ m := by
      unfold m
      rw [Nat.mul_left_comm]
      exact Nat.dvd_mul_right _ _
    exact Nat.dvd_trans (Nat.mul_dvd_mul (Nat.dvd_refl 3) hd) (Nat.dvd_mul_left _ _)
  have hp : 0<M*v := Nat.pos_of_ne_zero
    (by intro he; rw [he,Nat.mul_zero] at ha; omega)
  have h3 := mover k (2*(M*v)) (Nat.mul_pos (by decide) hp)
  rw [Nat.mul_left_comm (2^k),Nat.mul_left_comm (3^k)] at h3
  exact (mover k (M*v) hp).encadena (h2.encadena h3.inv)

def admite (M : Nat) (p : Afin) := p.1%M == 0 && p.2%M == 0

theorem aceptar {M : Nat} (h : Hip M) (v : Nat) : Acepta (admite M) v := by
  intro p hp hh
  simp only [admite,Bool.and_eq_true,beq_iff_eq] at hh
  apply h _ (by unfold valor; omega)
  exact Nat.dvd_add (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hh.1)
    (Nat.dvd_mul_right _ v)) (Nat.dvd_of_mod_eq_zero hh.2)

def Familia (M a b : Nat) := ∀ v, 1<a*v+b → Hip M → Cae (a*v+b)

theorem cert {M a b : Nat} (z : Afin) (qs : List Afin)
    (hh : valido (admite M) (a,b) z qs=true)
    (hm : 0<z.2 ∧ z.1≤a ∧ (z.2<b ∨ (z.2=b ∧ b=1 ∧ z.1<a))) :
    Familia M a b := by
  intro v hv h
  refine ⟨valor z v,?_,?_,encadenar (a,b) z v qs (aceptar h v) hh⟩
  · unfold valor
    omega
  · unfold valor
    have hl := Nat.mul_le_mul_right v hm.2.1
    rcases hm.2.2 with he|⟨he,hb,ha⟩
    · omega
    · have hp : 0<v := Nat.pos_of_ne_zero (by intro h0; rw [h0,Nat.mul_zero] at hv; omega)
      have := Nat.mul_lt_mul_of_pos_right ha hp
      omega

theorem dos {M a b : Nat} (he : Familia M (2*a) b) (ho : Familia M (2*a) (b+a)) :
    Familia M a b := by
  intro v hv h
  rcases ramas_paridad a b v with e|e
  · rw [e] at hv ⊢
    exact he _ hv h
  · rw [e] at hv ⊢
    exact ho _ hv h

def Desciende (M : Nat) := ∀ n, 1<n → Hip M → Cae n

theorem cubrir {M D : Nat} (hd : 0<D)
    (ht : ∀ b, 0<b → b≤D → Familia M D b) : Desciende M := by
  intro n hn h
  let b := (n-1)%D+1
  have hu := Nat.mod_lt (n-1) hd
  have he : D*((n-1)/D)+b=n := by
    unfold b
    have := Nat.mod_add_div (n-1) D
    omega
  have hg := ht b (by unfold b; omega) (by unfold b; omega) ((n-1)/D) (by omega) h
  rwa [he] at hg

theorem equivalencia {M : Nat} (hm : M%2=1) (hd : Desciende M) :
    (∀ n, 0<n → Llega n) ↔ Saltos M := by
  constructor
  · intro h x hx _
    have he := h x hx
    have hf := h (SieteRelojes.destino x 1) (by
      have := SieteRelojes.escala x 1
      omega)
    obtain ⟨i,hi⟩ := he
    obtain ⟨j,hj⟩ := hf
    exact ⟨1,by decide,by decide,i,j,hi.trans hj.symm⟩
  intro h
  have hr := suficientes hm h
  have ht : ∀ n, 0<n → Une n 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases he : n=1
      · rw [he]
        exact identidad _
      obtain ⟨y,hy,hl,hg⟩ := hd n (by omega) hr
      exact hg.encadena (ih y hl hy)
  intro n hn
  apply hasta hn _ n hn (by omega)
  exact fun k hk _ => (ht k (by omega)).encadena (ht (2*k) (by omega)).inv

#print axioms suficientes
#print axioms cert
#print axioms equivalencia
end Multiplo
