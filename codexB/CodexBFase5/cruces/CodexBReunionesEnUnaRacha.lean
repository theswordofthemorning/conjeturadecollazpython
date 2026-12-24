import CodexBDosSitiosAlLimite

/- Codex B · R322. Dentro de dos rachas sólo son posibles encuentros si la razón de D está formada por doses y treses. -/
namespace CodexBReunionesEnUnaRacha
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBLaDistanciaDeLosTres (D Racha tamano cadena costo enlaces)
open CodexBDiferenciaDeDosLecturas (Ocurre simetria opuesta traslada)
open CodexBDosRamasQueSubenJuntas (ala natural tipo inicial primer_paso tramo cifra_d disjuntas)
open CodexBNingunMargenConstante (eleva)
open CodexBCincoLetras (lee pos tabla inicio fin)
open CodexBOchoFilas (origen concreta)
open Salidas (T iterar sumar)
open CodexBEncuentroTrasElAscenso (pareja)
open CodexBTriangulacionDeTodasLasRamas (Ve Alcanza)
open CodexBMismoViajeEnCincoLetras (visita identidad)
open CodexBPalabrasDeCincoLetras (avanza)
open IgualdadIdentitaria (Identicos)
open CodexBRelojDeLosTres (recorta)
open CodexBEncuentroTrasElAscenso (doble cuatro)
open CodexBDosRamasQueSubenJuntas (asciende)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y p a b c n i j k r L P w t : ℕ} {d e : ℤ}
set_option maxHeartbeats 1750000

theorem transforma (l : Sitio x) (g : Racha x i) :
    ∃ a b : ℕ, 2^a*D (U^[i] x)=3^b*D x := by
  induction i generalizing x with
  | zero => exact ⟨0,0,rfl⟩
  | succ i ih =>
    obtain ⟨a,b,h⟩ := ih (sitio l) (recorta g)
    rw [Function.iterate_succ_apply]
    rcases enlaces l (g 0 (by omega)) with ⟨_,_,e⟩|⟨_,_,e⟩
    · refine ⟨3+a,b+1,?_⟩
      rw [pow_add,mul_assoc,h,pow_succ 3 b,show (2:ℕ)^3=8 by decide,
        mul_left_comm 8, e,mul_assoc]
    refine ⟨2+a,b,?_⟩
    rw [pow_add,mul_assoc,h,show (2:ℕ)^2=4 by decide,mul_left_comm 4,e]

theorem proporcion (l : Sitio x) (m : Sitio y)
    (g : Racha x i) (h : Racha y j) (e : U^[i] x=U^[j] y) :
    ∃ a b c t : ℕ, 2^a*3^b*D x=2^c*3^t*D y := by
  obtain ⟨u,v,s⟩ := transforma l g
  obtain ⟨r,w,f⟩ := transforma m h
  refine ⟨r,v,u,w,?_⟩
  rw [mul_assoc,←s,e,mul_left_comm,f,mul_assoc]

theorem separa (l : Sitio x) (m : Sitio y)
    (g : Racha x r) (h : Racha y r) (q : 14*D x=47*D y) : ¬Alcanza x y r := by
  rintro ⟨i,j,u,v,e⟩
  obtain ⟨a,b,c,t,f⟩ := proporcion l m (i:= i) (j:=j)
    (fun z s=>g z (by omega)) (fun z s=>h z (by omega)) e
  have w : 47*(2^a*3^b)=14*(2^c*3^t) := by
    apply Nat.eq_of_mul_eq_mul_right (tamano l).1
    rw [mul_assoc,f,mul_assoc 14,mul_left_comm 47,←q,mul_left_comm 14]
  have k : Nat.Coprime 7 (47*(2^a*3^b)) := Nat.Coprime.mul_right (by decide)
    (Nat.Coprime.mul_right ((by decide : Nat.Coprime 7 2).pow_right _)
      ((by decide : Nat.Coprime 7 3).pow_right _))
  have d : 7∣47*(2^a*3^b) := by rw [w];exact dvd_mul_of_dvd_left (by decide) _
  have s : 7∣1 := k.dvd_of_dvd_mul_left (by rwa [mul_one])
  omega

end CodexBReunionesEnUnaRacha
#print axioms CodexBReunionesEnUnaRacha.transforma
#print axioms CodexBReunionesEnUnaRacha.proporcion
#print axioms CodexBReunionesEnUnaRacha.separa
