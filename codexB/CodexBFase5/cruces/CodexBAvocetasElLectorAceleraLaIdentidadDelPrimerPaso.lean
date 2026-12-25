import CodexBAvocetasCadaDosTritosCuestanCincoPasosConUnaReservaFija

/- Codex B · R2117 · Avocetas. El lector de cinco tritos reduce
el número de cifras que hay que fijar. El socio sigue llegando
al primer paso del origen con una sola identidad para toda la clase. -/
namespace CodexBAvocetasElLectorAceleraLaIdentidadDelPrimerPaso
open Salidas (iterar T sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElSumandoDeLaColumna (identidad)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasUnaContinuacionTernariaDaLaRachaElegida (racha)
open CodexBAvocetasCadaProgresionImparContieneUnaReglaAlPrimerPaso (impar)
open CodexBAvocetasCadaDosTritosCuestanCincoPasosConUnaReservaFija (inversa cola valido)

def pasos (U : ℕ) := (5*(U+1)+10)/2+cola (U+1)

def Linea (x D U k y : ℕ) := ∀t : ℕ,
  let X := x+modulo D (U+cola (U+1))*t
  let Y := y+2^(D-1+k)*t
  0<Y ∧ Y<X ∧ iterar k Y=T X

variable {x d U k y : ℕ}

theorem una (x d U t : ℕ) (h : x%2=1) :
    T (x+modulo (1+d) U*t)=T x+3^(U+1)*(2^d*t) := by
  have a : peso 1 x=1 := by simp [peso,h]
  rw [modulo,pow_add,mul_assoc,mul_assoc]
  change iterar 1 (x+2^1*(2^d*(3^U*t)))=iterar 1 x+_
  rw [(alzar ..).1,a,pow_succ]
  ring

theorem linea (h : x%2=1) (p : 0<y) (g : iterar k y=T x)
    (w : peso k y=U+cola (U+1)+1) (b : 2^k*2<3^peso k y) :
    Linea x (1+d) U k y := by
  intro t
  let n := x+modulo (1+d) (U+cola (U+1))*t
  let z := y+2^(1+d-1+k)*t
  have e : iterar k z=T n ∧ peso k z=peso k y := by
    unfold n z
    rw [una _ _ _ _ h,show 1+d-1+k=k+d by omega,pow_add (2:ℕ),mul_assoc]
    rw [(alzar ..).1,(alzar ..).2,g,w]
    exact ⟨rfl,rfl⟩
  have i : 0<n := by unfold n;omega
  have l : T n≤2*n := by unfold T;split <;> omega
  refine ⟨by change 0<z;unfold z; omega,?_,e.1⟩
  change z<n
  apply Nat.lt_of_mul_lt_mul_left (a:=3^peso k z)
  calc
    _ ≤ 2^k*iterar k z := by rw [identidad];omega
    _ ≤ 2^k*(2*n) := Nat.mul_le_mul_left _ (e.1.trans_le l)
    _ < _ := by rw [←mul_assoc,e.2];exact Nat.mul_lt_mul_of_pos_right b i

theorem rapida {D : ℕ} (l : 1≤D) (h : x%2=1) (U : ℕ) :
    ∃q<3^(cola (U+1)),∃k≤pasos U,∃y,Linea (x+modulo D U*q) D U k y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  have t : (T x)%3≠0 := by unfold T;split <;> omega
  obtain ⟨k,b,c,e,w⟩ := inversa t (U+1)
  obtain ⟨q,r,y,j,f,u⟩ := racha c (k+d) (cola (U+1)) (by unfold cola;omega)
  refine ⟨q,r,cola (U+1)+k,by unfold pasos;omega,y,linea (impar (by omega) h U q) j ?_ ?_ ?_⟩
  · rw [sumar,f,pow_add,mul_assoc,(alzar ..).1,e,w,una _ _ _ _ h]
  · rw [Cota.sumaPeso,f,pow_add (2:ℕ) k d,mul_assoc (2^k) (2^d),(alzar ..).2,u,w]
    omega
  · rw [Cota.sumaPeso,f,pow_add (2:ℕ) k d,mul_assoc (2^k) (2^d),(alzar ..).2,u,w]
    exact valido b

theorem suficiente {D : ℕ} (l : 1≤D) (s : Linea x D U k y) :
    Unica x D (U+cola (U+1)) := ⟨1,l,k,y,2^(D-1+k),s⟩

end CodexBAvocetasElLectorAceleraLaIdentidadDelPrimerPaso
#print axioms CodexBAvocetasElLectorAceleraLaIdentidadDelPrimerPaso.una
#print axioms CodexBAvocetasElLectorAceleraLaIdentidadDelPrimerPaso.linea
#print axioms CodexBAvocetasElLectorAceleraLaIdentidadDelPrimerPaso.rapida
#print axioms CodexBAvocetasElLectorAceleraLaIdentidadDelPrimerPaso.suficiente
