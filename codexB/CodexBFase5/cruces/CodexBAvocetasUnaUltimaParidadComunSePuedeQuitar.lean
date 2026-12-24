import CodexBAvocetasSeNecesitanSietePasosParesParaEntrarPorElOtroLado

/- Codex B · R1878 · Avocetas. Si los dos viajeros dan el último paso desde la misma paridad, la comparación y el desempate ya se resolvían una hora antes en ambos relojes. -/
namespace CodexBAvocetasUnaUltimaParidadComunSePuedeQuitar
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa distinta)
open CodexBAvocetasElRitmoDeLasSegundasClases (uno no_juntas)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Gana Mejor decide_rectangulo)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas)
open CodexBAvocetasDecidirTodasLasEsquinasConLasListasCortas (examina primera)
open CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos (cupo)
open CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible (vuelta todo)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (Base)
open CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo (Repite Desde)
open CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores (Comun comun pasa posee forzoso)
open CodexBAvocetasCuandoLaUltimaFechaPuedeSerUnDescenso (mejor_cero baja sin_pausa)
open CodexBAvocetasElPeriodoMinimoDeLosDosRelojes (binario)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {F : ℕ → Prop}
open CodexBAvocetasLasDosBasesQueSeSeparanAlPasoVeintidos (positiva negativa testigo tercero)
open CodexBAvocetasDesdeVeintidosSeNecesitaElTercerBit (escala tercer_bit)
open CodexBAvocetasLaRamaRivalEnLosUltimosTresImpares (regreso huella tres_impares)
open CodexBAvocetasSeNecesitanSietePasosParesParaEntrarPorElOtroLado (cota final_par excluye)

theorem final_paso (d n : ℕ) : iterar (d+1) n=T (iterar d n) := by
  rw [sumar];simp only [iterar]

theorem suprime (h : iterar (k+1) x=iterar (d+1) n) (s : iterar k x%2=iterar d n%2)
    (v : 2^(k+1)*3^peso (d+1) n<2^(d+1)*3^peso (k+1) x ∨
      (2^(k+1)*3^peso (d+1) n=2^(d+1)*3^peso (k+1) x ∧ x<n)) :
    Mejor n d k := by
  rw [final_paso,final_paso,T,T] at h
  refine ⟨x,by split at h <;> split at h <;> omega,?_⟩
  let a := 2*3^(iterar d n%2)
  have p : 0<a := by unfold a;positivity
  have r : 2^(k+1)*3^peso (d+1) n=2^k*3^peso d n*a := by
    rw [partes,pow_succ,pow_add];unfold a;ring
  have t : 2^(d+1)*3^peso (k+1) x=2^d*3^peso k x*a := by
    rw [partes,s,pow_succ,pow_add];unfold a;ring
  rw [r,t] at v
  rcases v with b|⟨b,c⟩
  · exact .inl (Nat.lt_of_mul_lt_mul_right b)
  exact .inr ⟨Nat.eq_of_mul_eq_mul_right p b,c⟩

theorem ultimos (e : iterar (k+1) x=iterar 3 n) (a : n%2=1) (b : iterar 1 n%2=1)
    (u : k+1≤21) (v : 2^(k+1)*3^peso 3 n≤2^3*3^peso (k+1) x) :
    iterar k x%2=iterar 2 n%2 := by
  have l : iterar 1 n=(3*n+1)/2 := by simp [iterar,T,show n%2≠0 by omega]
  have t : iterar 2 n=(3*iterar 1 n+1)/2 := by rw [final_paso,T];split <;> omega
  by_cases p : iterar 2 n%2=0
  · rw [final_paso,final_paso 2,T,T] at e
    split at e <;> omega
  have q : iterar 2 n%2=1 := by omega
  have f : iterar 3 n=(3*iterar 2 n+1)/2 := by rw [final_paso,T];split <;> omega
  have g : peso 3 n=3 := by
    have w : peso 1 n=1 := by simp [peso,a]
    rw [show (3:ℕ)=2+1 by rfl,partes 2,partes 1,w,b,q]
  rw [g] at v
  obtain ⟨z,m⟩ : ∃z,iterar 3 n=26+27*z := by
    refine ⟨n/8,?_⟩
    omega
  rw [q]
  exact excluye v u (e.trans m)

end CodexBAvocetasUnaUltimaParidadComunSePuedeQuitar
#print axioms CodexBAvocetasUnaUltimaParidadComunSePuedeQuitar.final_paso
#print axioms CodexBAvocetasUnaUltimaParidadComunSePuedeQuitar.suprime
#print axioms CodexBAvocetasUnaUltimaParidadComunSePuedeQuitar.ultimos
