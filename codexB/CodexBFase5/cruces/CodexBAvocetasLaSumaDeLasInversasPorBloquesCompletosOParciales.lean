import CodexBAvocetasCadaPosicionSeCargaAUnTerminoDistintoDeLaGuia

/- Codex B · R2003 · Avocetas. Con N bloques de hasta B pasos, la identidad de las reuniones ordenadas obliga a ocho veces la distancia a ser a lo sumo tres veces N por la suma de fases de B. -/
namespace CodexBAvocetasLaSumaDeLasInversasPorBloquesCompletosOParciales
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja escala limites)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (diferencia)
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (encadena)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
open CodexBAvocetasTreintaYDosMillonesDePasosDelRival (conjunto)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior bajo resta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R S : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasElMayorInversoSePuedePonerAlPrincipioDelBloque (Malla despues antes enlaza)
open CodexBAvocetasCadaPosicionSeCargaAUnTerminoDistintoDeLaGuia (total mueve gira suma_una)

theorem positiva_total (B : ℕ) : 0≤total B :=
  sum_nonneg fun i _=>le_trans (by norm_num : (0:ℚ)≤1/3) (rango i).1.le

theorem acotada (a : Malla B) (w : Franja α L n) (b : t≤B) (l : s+t≤L) :
    ∑i ∈ range t,inversa (s+i) n≤3/2*total B := by
  by_cases p : t=0
  · rw [p,range_zero,sum_empty]
    exact mul_nonneg (by norm_num) (positiva_total _)
  have v : (range t).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨k,z,h⟩ := exists_max_image _ (fun i=>inversa (s+i) n) v
  have u := mem_range.mp z
  exact (suma_una a b u (fun _ r=>h _ (mem_range.mpr r))).trans
    (mul_le_mul_of_nonneg_right ((w.2.2 _ (by omega)).1.trans w.2.1.le) (positiva_total _))

theorem varias (a : Malla B) (w : Franja α L n) (b : L≤N*B) :
    ∑i ∈ range L,inversa i n≤(N:ℚ)*(3/2*total B) := by
  induction N generalizing L with
  | zero =>
    rw [zero_mul] at b
    simp [show L=0 by omega]
  | succ N ih =>
    rw [Nat.succ_mul] at b
    have p := ih (CodexBAvocetasUnTopeComunParaTodasLasPrimerasReunionesOrdenadas.reduce_franja w (Nat.sub_le L B)) (by omega)
    have q : L-B+min L B=L := by omega
    have y := acotada a w (min_le_right L B) q.le
    have r := sum_range_add (fun i=>inversa i n) (L-B) (min L B)
    rw [q] at r
    rw [r,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add p y

theorem agrupada (a : Malla B) (w : Franja α L n) (b : L≤N*B)
    (h : Paralela L n (n+j)) : 8*(j:ℚ)≤3*N*total B := by
  have e := diferencia h
  have r := varias a w b
  rw [sum_sub_distrib] at e
  push_cast at e
  have f : 0≤∑i ∈ range L,inversa i (n+j) := sum_nonneg fun _ _=>(positiva ..).le
  linarith only [e,r,f]

end CodexBAvocetasLaSumaDeLasInversasPorBloquesCompletosOParciales
#print axioms CodexBAvocetasLaSumaDeLasInversasPorBloquesCompletosOParciales.positiva_total
#print axioms CodexBAvocetasLaSumaDeLasInversasPorBloquesCompletosOParciales.acotada
#print axioms CodexBAvocetasLaSumaDeLasInversasPorBloquesCompletosOParciales.varias
#print axioms CodexBAvocetasLaSumaDeLasInversasPorBloquesCompletosOParciales.agrupada
