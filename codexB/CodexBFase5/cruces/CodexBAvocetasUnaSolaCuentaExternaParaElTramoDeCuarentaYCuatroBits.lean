import CodexBAvocetasLosOnceTestigosDeLaFilaQuinientosOchentaYCuatro

/- Codex B · R1683 · Avocetas. Si la fila de 584 tiene a lo sumo once entradas, el último cruce es 688 y las once bajas son las primeras de sus respectivas órbitas. -/
namespace CodexBAvocetasUnaSolaCuentaExternaParaElTramoDeCuarentaYCuatroBits
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasEmpezarDespuesDelMinimo (Firme)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite siguiente)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza decide_pesos)
open CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido (Primer Corte mirar correcto verifica primero)
open CodexBAvocetasLosDosCrucesFinalesDelMapaDeCuarentaYCuatro (menor mayor juntos dos)
open CodexBAvocetasLosOnceTestigosDeLaFilaQuinientosOchentaYCuatro (once firmas cantidad rango)
open CodexBAvocetasDelCensoDeCuarentaYCuatroALosDosRelojes (Censo tramo44)
open CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos (Datos36)
open CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero (Tramo Cuadrado)
open CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado (inferior)

noncomputable def fila : Finset ℕ := by
  classical
  exact (range (2^44)).filter fun n=>Firme 584 n

theorem en_fila : x ∈ fila ↔ x<2^44 ∧ Firme 584 x := by
  classical
  simp [fila]

theorem fila_igual (g : fila.card≤11) : once=fila := by
  refine eq_of_subset_of_card_le ?_ (g.trans_eq cantidad.symm)
  intro x h
  obtain ⟨d,w,y,p,_,_,v⟩ := firmas x h
  exact en_fila.mpr ⟨(rango x h).2,fun j u=>v.1.1 j (by omega)⟩

theorem censo (g : fila.card≤11) : Censo 44 688 := by
  intro x h
  by_contra t
  have e : x ∈ fila := en_fila.mpr ⟨h,fun i l=>le_of_not_gt fun v=>t ⟨i,by omega,v⟩⟩
  rw [←fila_igual g] at e
  obtain ⟨d,w,y,_,u,_,v⟩ := firmas x e
  exact t ⟨d,u,v.1.2⟩

theorem preciso : ¬Censo 44 687 := by
  intro t
  obtain ⟨j,l,u⟩ := t 13179928405231 (by decide)
  exact u.not_ge (menor.1.1 j (by omega))

theorem descensos (g : fila.card≤11) (t : x ∈ fila) :
    ∃d,584<d ∧ d≤688 ∧ iterar d x<x ∧ ∀i<d,x≤ iterar i x := by
  rw [←fila_igual g] at t
  obtain ⟨d,w,y,p,u,l,v⟩ := firmas x t
  exact ⟨d,p,u,v.2.2.trans_lt l,fun _ a=>inferior v.1.1 a⟩

theorem tramo (a : Datos36) (g : fila.card≤11) : Tramo 17592186044186 :=
  tramo44 a (by decide : 2≤688) (by decide) (censo g)

theorem plazos (a : Datos36) (g : fila.card≤11) : Cuadrado 8006262 :=
  CodexBAvocetasDeLosDosConjuntosALaPeriodicidadEnDosRelojes.ocho a (by decide : 2≤688) (by decide) (censo g)

end CodexBAvocetasUnaSolaCuentaExternaParaElTramoDeCuarentaYCuatroBits
#print axioms CodexBAvocetasUnaSolaCuentaExternaParaElTramoDeCuarentaYCuatroBits.en_fila
#print axioms CodexBAvocetasUnaSolaCuentaExternaParaElTramoDeCuarentaYCuatroBits.fila_igual
#print axioms CodexBAvocetasUnaSolaCuentaExternaParaElTramoDeCuarentaYCuatroBits.censo
#print axioms CodexBAvocetasUnaSolaCuentaExternaParaElTramoDeCuarentaYCuatroBits.preciso
#print axioms CodexBAvocetasUnaSolaCuentaExternaParaElTramoDeCuarentaYCuatroBits.descensos
#print axioms CodexBAvocetasUnaSolaCuentaExternaParaElTramoDeCuarentaYCuatroBits.tramo
#print axioms CodexBAvocetasUnaSolaCuentaExternaParaElTramoDeCuarentaYCuatroBits.plazos
