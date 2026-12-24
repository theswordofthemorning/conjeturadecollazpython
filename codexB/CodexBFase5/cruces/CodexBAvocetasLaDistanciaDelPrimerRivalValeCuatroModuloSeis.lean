import CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales

/- Codex B · R1906 · Avocetas. La suma de las diferencias de inversas es cuatro veces la distancia. El rival tras el primer paso está más arriba y su separación es cuatro módulo seis. -/
namespace CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes impar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (exacto)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa activa iguala)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (entra)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior resta bajo orden perfil Extremo)
open CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas (retrocede desde preparados)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo divide)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (SinAtajo ConAtajo)
open CodexBAvocetasElPesoEnTodosLosCortesDelPrimerRival (anterior presion reloj filtra)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {α β γ θ ω : ℚ}
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (escala Franja limites entra_en_franja parte coincide)
open CodexBAvocetasDosPasosFijanElRestoDeLaGuia (pesos paridades recorte)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela impar_primero recorta iguala_pesos traslada)

theorem mas_peso (h : peso i n≤peso i x) : inversa i x≤ inversa i n := by
  unfold inversa
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)

theorem diferencia (h : Paralela L n x) :
    4*((x:ℚ)-n)=∑i ∈ range L,(inversa i n-inversa i x) := by
  have e := exacto L n
  have v : inversa L n=inversa L x := by rw [inversa,inversa,h.2.1]
  rw [h.1,v] at e
  rw [sum_sub_distrib]
  linarith only [e,v,exacto L x,CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.suma L n,
    CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.suma L x]

theorem intervalo (w : Franja α L n) (h : Paralela L n x) :
    n≤x ∧ 8*(x-n)≤3*L := by
  have a : 0≤∑i ∈ range L,(inversa i n-inversa i x) :=
    sum_nonneg fun i t=>sub_nonneg.mpr (mas_peso (h.2.2 i (mem_range.mp t).le))
  have b : ∑i ∈ range L,(inversa i n-inversa i x)≤∑_i ∈ range L,(3:ℚ)/2 := by
    apply sum_le_sum
    intro i t
    exact ((sub_le_self _ (positiva ..).le).trans (w.2.2 i (mem_range.mp t).le).1).trans w.2.1.le
  rw [←diferencia h] at a b
  rw [sum_const,card_range,nsmul_eq_mul] at b
  have g : (n:ℚ)≤x := by linarith only [a]
  have p : 8*(x:ℚ)≤3*(L:ℚ)+8*n := by linarith only [b]
  have u : 8*x≤3*L+8*n := by exact_mod_cast p
  exact ⟨by exact_mod_cast g,by omega⟩

theorem distancia (w : Franja α L n) (h : Paralela L n x)
    (a : n%3=1) (b : x%3=2) :
    ∃j,x=n+j ∧ j%6=4 ∧ 8*j≤3*L := by
  obtain ⟨p,t⟩ := intervalo w h
  have r : 1≤L := by omega
  have v := (w.2.2 1 r).1
  have o := h.2.2 1 r
  rw [inversa,peso,peso] at v
  rw [peso,peso,peso,peso] at o
  have g : n%2=1 := by
    by_contra! k
    rw [show n%2=0 by omega] at v
    norm_num at v
    linarith only [v,w.2.1]
  exact ⟨x-n,by omega,by omega,t⟩

theorem inicial (e : Extremo (L+2) y) (m : Inicial y 0 (L+1) x) :
    ∃n j, n%3=1 ∧ T x=n+j ∧ j%6=4 ∧ 8*j≤3*L ∧ Franja (escala L) L n ∧
      Paralela L n (n+j) := by
  obtain ⟨n,a,v,z⟩ := recorte (reloj m).1 e
  have w := coincide z (reloj m).1
  have h := traslada m v z
  obtain ⟨j,t,b,c⟩ := distancia w h a (recorta m).1
  exact ⟨n,j,a,t,b,c,w,t ▸ h⟩

end CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis
#print axioms CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis.mas_peso
#print axioms CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis.diferencia
#print axioms CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis.intervalo
#print axioms CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis.distancia
#print axioms CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis.inicial
