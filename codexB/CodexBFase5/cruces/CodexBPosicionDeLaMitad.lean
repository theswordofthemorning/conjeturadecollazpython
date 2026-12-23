import CodexBCapa25
import CodexBPrimeraBanda
import CodexBDistanciaDeLaRed
import PadrePar

/- Codex B · Una V con coordenadas fijas, precedida por un tramo
   en que todo compañero menor tiene que pagar muchos pasos impares. -/
namespace CodexBPosicionDeLaMitad
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBImpulsoDelUltimo (racha)
open CodexBPrimeraTrasLaRacha (extremo altura mitad)
open CodexBPrimeraBanda (fuerza)
open CodexBProlongaLaAltura (altas supera)
open CodexBVisita (paso)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y i j m b v : ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 35000

structure Zona (m b x : ℕ) : Prop where
  largo : 44 ≤ m
  fondo : 2 ≤ b
  origen : ∃ v, x=RelojPar.origen 65535 b v
  unos : 2^m∣x+1
  doble : 4∣iterar m x

theorem trazo (p : 2^m∣x+1) (l : i≤m) :
    3^i∣iterar i x+1 := by
  have e := extremo (racha p l).2
  exact (Nat.Coprime.pow i i (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left ⟨_,e.symm⟩

theorem final (e : x+1=2^m*v) : iterar m x+1=3^m*v := by
  have h := extremo (racha (show 2^m∣x+1 from ⟨v,e⟩) le_rfl).2
  rw [e,mul_left_comm] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^m) h.symm

theorem padres (a : Zona m b x) :
    x%589824=65535 ∧ (x/2)%589824=327679 ∧ viajero x ∧ viajero (x/2) ∧ x/2<x := by
  obtain ⟨v,q⟩ := a.origen
  have t : 2^17∣x+1 := dvd_trans (Nat.pow_dvd_pow _ (show 17≤m by have := a.largo;omega)) a.unos
  have u : 9∣3^b*v := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 a.fondo) _
  unfold RelojPar.origen at q
  have h : x%589824=65535 := by omega
  have g : (x/2)%589824=327679 := by omega
  refine ⟨h,g,?_,?_,by omega⟩
  · rw [viajero,h];decide +kernel
  rw [viajero,g];decide +kernel

theorem alta (a : Zona m b x) : ∀ i, 0 < i → i≤m+2 → x < iterar i x := by
  have l := a.largo
  obtain ⟨_,_,_,_,p⟩ := padres a
  have e : altas 0 x := fun _ u v=>by omega
  have h := fuerza (a:=m) e (by rw [iterar];exact ⟨by omega,a.unos,a.doble⟩)
  rw [zero_add] at h
  exact supera h (by omega)

theorem encuentro (a : Zona m b x) :
    iterar (m+2) x=iterar (m+1) (x/2) ∧ peso (m+2) x=m ∧ peso (m+1) (x/2)=m := by
  have l := a.largo
  have z := altura (by omega : 0<m) a.unos
  have d : 2^(m-1)∣x/2+1 := by
    obtain ⟨v,q⟩ := a.unos
    rw [show m=m-1+1 by omega,pow_succ',mul_assoc] at q
    exact ⟨v,by omega⟩
  refine ⟨mitad (by omega) a.unos a.doble,?_,?_⟩
  · rw [Cota.sumaPeso,(racha a.unos le_rfl).2]
    have p := a.doble
    simp only [peso,T]
    split_ifs <;> omega
  rw [show m+1=m-1+2 by omega,Cota.sumaPeso,(racha d le_rfl).2]
  have p := a.doble
  simp only [peso,T]
  split_ifs <;> omega

theorem peaje (a : Zona m b x) (q : y<x) (l : i≤m)
    (e : iterar i x=iterar j y) : i+b<peso j y := by
  have h := a.largo
  obtain ⟨v,r⟩ := a.origen
  have d : 2^(m-16)∣iterar 16 x+1 := by
    obtain ⟨c,g⟩ := a.unos
    have u := extremo (racha a.unos (by omega : 16≤m)).2
    rw [g,show m=16+(m-16) by omega,pow_add,mul_assoc,mul_left_comm] at u
    exact ⟨3^16*c,by rw [mul_left_comm];exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2^16) u.symm⟩
  have s := RelojPar.antes (by decide) (by decide +kernel) RelojPar.caso r d q (by omega) e.symm
  rwa [(racha a.unos l).2] at s

theorem cerca (a : Zona m b x) (q : y<x) (c : j≤b)
    (e : iterar i x=iterar j y) : m+2≤ i := by
  have t := a.largo
  have h := Cota.tope j y
  by_contra! g
  rcases le_or_gt i m with l|l
  · have := peaje a q l e;omega
  rw [show i=m+1 by omega] at e
  cases j with
  | zero =>
    rw [iterar] at e
    have := alta a (m+1) (by omega) (by omega)
    omega
  | succ j =>
    have z := (altura (by omega : 0<m) a.unos).1
    have p := a.doble
    rw [paso,paso,T,T] at e
    have f : iterar m x=iterar j y := by split_ifs at e <;> omega
    have := peaje a q le_rfl f
    have := Cota.tope j y
    omega

end CodexBPosicionDeLaMitad
#print axioms CodexBPosicionDeLaMitad.padres
#print axioms CodexBPosicionDeLaMitad.alta
#print axioms CodexBPosicionDeLaMitad.encuentro
#print axioms CodexBPosicionDeLaMitad.peaje
#print axioms CodexBPosicionDeLaMitad.cerca
