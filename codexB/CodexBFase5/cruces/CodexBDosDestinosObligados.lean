import CodexBUnImparNoBasta

/- Codex B · Dos destinos de prueba para la llegada desde la
   fecha 16 de un padre con un solo paso impar adicional. -/
namespace CodexBDosDestinosObligados
open Salidas (iterar T)
open Reinicios (peso)
open CodexBPresupuestoDeRodeo (Via)
open CodexBUnImparNoBasta (dos_bloqueos reduce pares bloquea)
open CodexBCicloTernario (posicion)
open CodexBVentanaTernaria (largo)
open CodexBClasesCriticas (pertenece)
open CodexBRedAmpliada (via)
open CodexBInversionTernaria (ajena incompatible)
open CodexBNudoDeV (En)
open CodexBResiduoTrazo (expresa)
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000
set_option Elab.async false

def z1 := 128067937055
def z2 := 129610328246
def u1 := 85378624703
def u2 := 86406885497
def d1 := 7874257
def d2 := 12822639

def llega (r z m : ℕ) := ∃ y, En r y ∧ ∃ n, Via (iterar 16 y) z n m
def prueba (r : ℕ) := llega r z1 1 ∧ llega r z2 1
def tramo (r h l : ℕ) := ∃ j<l, 2^j*u1 ≡ iterar 16 r [MOD 3^h]
def acepta (r : ℕ) := peso 16 r≤12 ∨
  (peso 16 r=13 ∧ tramo r 15 d1) ∨ (peso 16 r=14 ∧ tramo r 16 3467545)

def caso (z u d : ℕ) := z%3≠0 ∧ ajena 18 z=true ∧ 0<d ∧
  3*u+1=2*z ∧ pertenece (2*z) ∧ pertenece (2^d*u)

theorem primero : caso z1 u1 d1 := by
  refine ⟨by decide,by decide +kernel,by decide,by decide,⟨(67849516456,23),
    by decide +kernel,by decide⟩,⟨(26259057853,23),by decide +kernel,?_⟩⟩
  rw [reduce]
  decide +kernel

theorem segundo : caso z2 u2 d2 := by
  refine ⟨by decide,by decide +kernel,by decide,by decide,⟨(8172179620,21),
    by decide +kernel,by decide⟩,⟨(18635647264,23),by decide +kernel,?_⟩⟩
  rw [reduce]
  decide +kernel

theorem a16 : 2^9355094*u2 ≡ u1 [MOD 3^16] := by
  rw [Nat.ModEq,reduce]
  decide +kernel

theorem a17 : 2^38052908*u2 ≡ u1 [MOD 3^17] := by
  rw [Nat.ModEq,reduce]
  decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes z1 z2 u1 u2 d1 d2
variable {z u d r y i j k h m a : ℕ}

theorem inicial (p : En r y) (l : h≤2+peso 16 r) :
    iterar 16 y ≡ iterar 16 r [MOD 3^h] :=
  (expresa (J:=16) (K:=2) (r:=r) (x:=y) (CodexBTachaPadres.padres.2 _ p.1).2 p.2).2.of_dvd
    (pow_dvd_pow 3 l)

theorem sin_impar (r : ℕ) : ¬llega r z1 0 := by
  rintro ⟨y,p,_,i,_,a,b,c⟩
  cases i with
  | zero =>
    rw [iterar] at b
    exact incompatible primero.2.1 (via p) (by rw [b])
  | succ i =>
    have q := a i (by omega)
    rw [Salidas.sumar,iterar,iterar,T] at b
    rw [Cota.sumaPeso,show peso 1 (iterar i (iterar 16 y))= iterar i (iterar 16 y)%2 by
      rw [peso,peso,add_zero]] at c
    have e : iterar i (iterar 16 y)=2*z1 := by split at b <;> omega
    exact bloquea primero.2.2.2.2.1 (dvd_mul_right _ _) (e ▸ q)

theorem fuerza (f : caso z u d) (p : llega r z 1) (l : h≤2+peso 16 r) :
    ∃ i<d, 2^i*u ≡ iterar 16 r [MOD 3^h] := by
  obtain ⟨y,q,_,i,_,a,b,c⟩ := p
  obtain ⟨_,g,t,e,v,w⟩ := f
  cases i with
  | zero =>
    rw [iterar] at b
    exact (incompatible g (via q) (by rw [b])).elim
  | succ i =>
    obtain ⟨j,s,x⟩ := dos_bloqueos v w t.ne' e a b c
    exact ⟨j,s,by rw [←x];exact inicial q l⟩

theorem relacion (p : prueba r) (l : k+1≤2+peso 16 r)
    (e : 2^a*u2 ≡ u1 [MOD 3^(k+1)]) (t : d2≤largo k) (b : d1+a≤largo k) :
    ∃ i<d1, 2^i*u1 ≡ iterar 16 r [MOD 3^(k+1)] ∧ i+a<d2 := by
  obtain ⟨i,v,c⟩ := fuerza primero p.1 l
  obtain ⟨j,w,g⟩ := fuerza segundo p.2 l
  have r : Nat.Coprime (3^(k+1)) u2 := (show Nat.Coprime 3 u2 by unfold u2;decide).pow_left _
  have q : 2^(i+a)*u2 ≡ 2^j*u2 [MOD 3^(k+1)] := by
    rw [pow_add 2,mul_assoc]
    exact ((e.mul_left _).trans c).trans g.symm
  have h := posicion (Nat.ModEq.cancel_right_of_coprime r q) (by omega)
  rw [Nat.mod_eq_of_lt (w.trans_le t)] at h
  exact ⟨i,v,c,by omega⟩

theorem necesita (p : prueba r) : acepta r := by
  unfold acepta
  by_cases l : peso 16 r≤12
  · exact .inl l
  by_cases t : peso 16 r=13
  · exact .inr (.inl ⟨t,fuerza primero p.1 (by omega)⟩)
  by_cases s : peso 16 r=14
  · obtain ⟨i,_,e,h⟩ := relacion p (k:=15) (by omega) a16 (by unfold d2 largo;decide)
      (by unfold d1 largo;decide)
    unfold d2 at h
    exact .inr (.inr ⟨s,i,by omega,e⟩)
  obtain ⟨i,_,_,h⟩ := relacion p (k:=16) (by omega) a17 (by unfold d2 largo;decide)
    (by unfold d1 largo;decide)
  unfold d2 at h
  omega

end CodexBDosDestinosObligados
#print axioms CodexBDosDestinosObligados.primero
#print axioms CodexBDosDestinosObligados.segundo
#print axioms CodexBDosDestinosObligados.sin_impar
#print axioms CodexBDosDestinosObligados.necesita
