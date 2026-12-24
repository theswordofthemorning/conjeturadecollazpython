import CodexBAvocetasLosDatosQueSeConservanAlUnirDosSumasDeFases

/- Codex B · R2015 · Avocetas. Una ficha de un solo paso inicia la verificación. Cada unión admitida conserva las cotas de toda la suma y de las fases del interior. -/
namespace CodexBAvocetasLaSumaUnidaConservaTodosLosIntervalos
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
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (llega unica)
open CodexBAvocetasCadaPosicionSeCargaAUnTerminoDistintoDeLaGuia (total)
open CodexBAvocetasLaSumaDeLasInversasPorBloquesCompletosOParciales (positiva_total)
open CodexBAvocetasCadaDescarteActualizaCuatroResultadosDelLaboratorio (Proteccion lleva)
open CodexBAvocetasElMayorInversoDeCadaFechaSeLeeUnaFechaDespues (valor peso_minimo tope tope_estricto)
open CodexBAvocetasUnaSolaPalabraAlcanzaTodosLosMaximosDeLaFranja (posible maxima caso valor_suma suma_maxima)
open CodexBAvocetasUnaSumaExactaEnLugarDeUnaCotaPorBloque (crece cuenta Test falla)
open CodexBAvocetasDosManerasDeUnirFasesYUnaSolaParaSumarlas (fase_positiva directa reescala recorta)
open CodexBAvocetasAritmeticaDeIntervalosParaMultiplicarLosDosTramos (unidad lee mul_i mul_s pos nneg uno adicion multiplo suelo techo menor mayor)
open CodexBAvocetasLosDatosQueSeConservanAlUnirDosSumasDeFases (Ficha Bien Cabe factor_final une fase_unida interior)

variable {x y : Ficha}

theorem creciente (h : a≤b) : lee a≤lee b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) pos.le

def inicio : Ficha := ⟨1,2*unidad/3,2*unidad/3+1,unidad,unidad,unidad⟩

theorem primera : Bien inicio := by
  have z : minimo 0=0 := by decide +kernel
  have u : minimo 1=1 := by decide +kernel
  norm_num [Bien,inicio,lee,unidad,total,fase,factor,z,u]

theorem correcta (f : Bien x) (g : Bien y) (h : Cabe x y) : Bien (une x y) := by
  have r := fase_unida f g h
  have p := recorta (j:=y.largo) (i:=x.largo) (fun _ t=>CodexBAvocetasLosDatosQueSeConservanAlUnirDosSumasDeFases.interior f g h t)
  unfold Bien une
  dsimp only
  rw [r,p,multiplo,multiplo,adicion,adicion]
  refine ⟨mul_le_mul_of_nonneg_left ((suelo ..).trans
    (mul_le_mul f.1 g.1 (nneg _) (fase_positiva _).le)) (by positivity),
    mul_le_mul_of_nonneg_left ((mul_le_mul f.2.1 g.2.1 (fase_positiva _).le (nneg _)).trans
    (techo ..)) (by positivity),?_,
    add_le_add f.2.2.2.1 ((suelo ..).trans (mul_le_mul f.1 g.2.2.2.1 (nneg _) (fase_positiva _).le)),
    add_le_add f.2.2.2.2
      ((mul_le_mul f.2.1 g.2.2.2.2 (positiva_total _) (nneg _)).trans (techo ..))⟩
  intro i t
  rcases lt_or_ge i x.largo with l|l
  · exact (creciente (min_le_left ..)).trans (f.2.2.1 i l)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have u : j<y.largo := by omega
  rw [directa (CodexBAvocetasLosDatosQueSeConservanAlUnirDosSumasDeFases.interior f g h u)]
  exact (creciente (min_le_right ..)).trans ((suelo ..).trans
    (mul_le_mul f.1 (g.2.2.1 j u) (nneg _) (fase_positiva _).le))

end CodexBAvocetasLaSumaUnidaConservaTodosLosIntervalos
#print axioms CodexBAvocetasLaSumaUnidaConservaTodosLosIntervalos.creciente
#print axioms CodexBAvocetasLaSumaUnidaConservaTodosLosIntervalos.primera
#print axioms CodexBAvocetasLaSumaUnidaConservaTodosLosIntervalos.correcta
