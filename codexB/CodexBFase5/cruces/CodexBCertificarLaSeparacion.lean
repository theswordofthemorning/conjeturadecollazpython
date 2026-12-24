import CodexBTodasLasDistanciasDelDibujo

/- Codex B · R311. Una inversa común convierte todos los pesos
   en pruebas de intervalo con potencias enteras. -/
namespace CodexBCertificarLaSeparacion
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBLaDistanciaDeLosTres (D Racha tamano cadena costo enlaces)
open CodexBDiferenciaDeDosLecturas (Ocurre simetria opuesta traslada)
open CodexBRelojDeLosTres (reloj a_derecha copia transporta)
open CodexBDistanciaEntreDosRachas (Puro quita junta)
open CodexBLaUltimaCifraDistintaDeTres (Borde salto termino ancho plazo correccion)
open CodexBUltimoTipoSuficiente (Filas afin relojes exacta)
open CodexBFinDeLosTres (al_leer)
open CodexBCincoLetras (de_sitio)
open CodexBPalabrasDeUnSoloViaje (acorta)
open CodexBElPesoFirmaLaDiferencia (Perfil Firma Corte filas necesaria coincide)
open CodexBTodasLasDistanciasDelDibujo (Otro Admite mapa)
open CodexBInduccionEnCincoLetras (peso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y a b c M K t s n i j k r L P : ℕ} {d e : ℤ}
set_option maxHeartbeats 1750000

def Margen (v m b : ℕ) := b≤v%m ∧ b≤m-v%m

instance (v m b : ℕ) : Decidable (Margen v m b) := by unfold Margen;infer_instance

theorem margen {v m : ℕ} (h : Margen v m b) (p : 0<m)
    (g : (m:ℤ) ∣ d-v) : b≤d.natAbs := by
  have k := Nat.mod_add_div v m
  have l : (m:ℤ)∣(v:ℤ)-(v%m:ℕ) := by
    refine ⟨v/m,?_⟩
    have a : v-v%m=m*(v/m) := by omega
    exact_mod_cast (show (v:ℤ)-(v%m:ℕ)=↑m*(↑(v/m:ℕ):ℤ) by
      rw [←Nat.cast_mul,←a,Nat.cast_sub (by omega)])
  obtain ⟨z,e⟩ := (show (m:ℤ)∣d-(v%m:ℕ) from by
    simpa only [sub_add_sub_cancel] using dvd_add g l)
  obtain ⟨u,w⟩ := h
  have a := Nat.mod_lt v p
  by_cases c : 0≤z
  · have := mul_nonneg (show (0:ℤ)≤m by omega) c
    omega
  have t := mul_le_mul_of_nonneg_left (show z≤-1 by omega) (show (0:ℤ)≤m by omega)
  rw [mul_neg_one] at t
  omega

def Inversa (K t M : ℕ) := (261*3^K*t)%(2^M)=1
instance (K t M : ℕ) : Decidable (Inversa K t M) := by unfold Inversa;infer_instance

def giro (K t P : ℕ) := 3^(K-P)*t

theorem inversa (p : Inversa K t M) (h : P≤K) (l : n≤M) :
    (2:ℤ)^n ∣ 261*3^P*(giro K t P:ℤ)-1 := by
  have a : (261:ℕ)*3^K*t=1+2^M*((261*3^K*t)/2^M) := by
    have s := Nat.mod_add_div (261*3^K*t) (2^M)
    unfold Inversa at p
    rwa [p,eq_comm] at s
  have f : (261:ℕ)*3^P*giro K t P=261*3^K*t := by
    rw [giro,←mul_assoc,mul_assoc 261,←pow_add,Nat.add_sub_of_le h]
  apply dvd_trans (pow_dvd_pow 2 l)
  refine ⟨↑((261*3^K*t)/2^M:ℕ),?_⟩
  have e := congrArg (fun i : ℕ=>(i:ℤ)) (f.trans a)
  push_cast at e ⊢
  omega

theorem inferior (p : Inversa K t M) (h : P≤K) (l : n≤M)
    (u : Margen (c*giro K t P) (2^n) b)
    (g : (2:ℤ)^n∣261*3^P*d-c) : b≤d.natAbs := by
  apply margen u (by positivity)
  push_cast
  have w := dvd_sub (dvd_mul_of_dvd_right g (giro K t P:ℤ))
    (dvd_mul_of_dvd_right (inversa p h l) d)
  convert w using 1
  ring

theorem cotas_perfil (h : Perfil i a L P) : i≤L ∧ P ≤ i := by
  obtain ⟨_,x,p,_,rfl,rfl⟩ := h
  exact ⟨(cotas x i).1,peso p i⟩

end CodexBCertificarLaSeparacion
#print axioms CodexBCertificarLaSeparacion.margen
#print axioms CodexBCertificarLaSeparacion.inversa
#print axioms CodexBCertificarLaSeparacion.inferior
#print axioms CodexBCertificarLaSeparacion.cotas_perfil
