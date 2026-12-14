/- Se permiten períodos que no sean mínimos. Un bloque sin repetición
   se registra con h=l. En ese caso no se compara ningún par. -/
import GruposRelativos
namespace Camaleonas.Repeticiones
open Salidas Intervalos Huecos Subespacios TresUnos Finset

structure Parte where
  a : ℕ
  l : ℕ
  h : ℕ
deriving DecidableEq

def dentro (p : Parte) (t : ℕ) := p.a≤t ∧ t<p.a+p.l

structure Palabra (x n : ℕ) (p : Parte) : Prop where
  positivo : 0<p.h
  cabe : p.h≤p.l
  fin : p.a+p.l≤n
  periodo : ∀ t, p.a≤t → t+p.h<p.a+p.l → iterar t x%2=iterar (t+p.h) x%2

def SinRetorno (x : ℕ) (p : Parte) : Prop :=
  p.h<p.l → iterar p.a x≠iterar (p.a+p.h) x

structure Lectura (x n : ℕ) (S : Finset Parte) : Prop where
  palabras : ∀ p ∈ S, Palabra x n p
  unica : ∀ t<n, ∃! p, p ∈ S ∧ dentro p t

def Abierta (x : ℕ) (S : Finset Parte) := ∀ p ∈ S, SinRetorno x p

variable {x n t : ℕ} {p : Parte} {S : Finset Parte}

theorem paridades (hp : Palabra x n p) (ht : t≤p.l-p.h) :
    desacuerdos t (iterar p.a x) (iterar (p.a+p.h) x)=0 := by
  apply sin_diferencias
  intro j hj
  rw [←sumar,←sumar,show p.a+p.h+j=p.a+j+p.h by omega]
  exact hp.periodo _ (by omega) (by omega)

theorem limpia (hp : Palabra x n p) (hs : SinRetorno x p)
    (hi : p.a≤t) (ht : t+p.h<p.a+p.l) : ¬Malo x p.h t := by
  have he := hp.periodo t hi ht
  have hv := sin_discrepar (paridades hp (show t-p.a≤p.l-p.h by omega))
  rw [←sumar,←sumar,Nat.add_sub_of_le hi,
    show p.a+p.h+(t-p.a)=t+p.h by omega] at hv
  unfold Malo Distinta
  rw [←sumar,add_comm p.h]
  rintro (h|h)
  · exact h he
  · rw [h,sub_self,mul_zero] at hv
    have hh := (mul_eq_zero.mp hv.symm).resolve_left (by positivity)
    exact hs (by omega) (by omega)

theorem longitud (hp : Palabra x n p) (hs : SinRetorno x p)
    {b : ℕ} (hb : x<2^b) : p.l < b+p.a+2*p.h := by
  by_cases ht : p.h<p.l
  · have hd := divisible (paridades hp le_rfl)
    rw [←Int.natAbs_dvd_natAbs,Int.natAbs_pow] at hd
    have hv := Nat.le_of_dvd (Int.natAbs_pos.mpr
      (show (iterar p.a x:ℤ)-iterar (p.a+p.h) x≠0 by have := hs ht; omega)) hd
    have h1 := (salida_bits hb p.a).trans_le (Nat.pow_le_pow_right (by decide)
      (show b+p.a≤b+p.a+p.h by omega))
    have h2 := salida_bits hb (p.a+p.h)
    rw [←add_assoc] at h2
    have he : 2^(p.l-p.h)<2^(b+p.a+p.h) :=
      hv.trans_lt (by omega)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp he
    omega
  have := hp.positivo
  omega

theorem unica_parte (hl : Lectura x n S) (h : p ∈ S) (ht : dentro p t)
    {q : Parte} (hq : q ∈ S) (hu : dentro q t) : p=q := by
  have hf := (hl.palabras p h).fin
  exact (hl.unica t (ht.2.trans_le hf)).unique ⟨h,ht⟩ ⟨hq,hu⟩

#print axioms paridades
#print axioms limpia
#print axioms longitud
#print axioms unica_parte
end Camaleonas.Repeticiones
