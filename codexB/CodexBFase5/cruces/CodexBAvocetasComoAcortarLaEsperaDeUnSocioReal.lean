import CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras

/- Codex B · R1603 · Avocetas. Si todos los orígenes menores que n y mayores que uno descienden a tiempo, el reloj del socio se puede cortar uniformemente. -/
namespace CodexBAvocetasComoAcortarLaEsperaDeUnSocioReal
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (eje)
open CodexBAvocetasDosTestigosQueCierranElDiagrama (no_cero)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria)
open CodexBAvocetasDosExtremosDeUnaListaQueSeRepite (Anclas Fila exige)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde separa largo grado)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana decide_rectangulo)
open CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo (periodo gana desde)
open CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde (minima esquina)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {I J : Finset (ℕ × ℕ)}
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Cabe Mismas misma pasa)
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo acuerdo alta anclas)
open CodexBAvocetasUnaPruebaDeRepeticionEnElPropioOrigen (copia encima corta)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosRivalesQuePuedenGanar (radio)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasCuantosRivalesExigeCompararPendientes (hasta)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja mejora coeficiente primer_descenso equivalen primero)

theorem espera (h : 2≤H) (a : 1<n) (b : ∀x,1<x → x<n → Baja H x) (v : x<n) :
    ∃j≤H,0<j ∧ iterar j x<n := by
  by_cases g : 1<x
  · obtain ⟨j,l,t⟩ := b x g v
    have c : 0<j := by
      by_contra! u
      rw [show j=0 by omega,iterar] at t
      omega
    exact ⟨j,l,c,t.trans v⟩
  have q : iterar 2 x=x := by
    rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;> decide +kernel
  exact ⟨2,h,by decide,q.trans_lt (lt_of_le_of_lt (le_of_not_gt g) a)⟩

theorem recorta (h : 2≤H) (a : 1<n) (b : ∀x,1<x → x<n → Baja H x)
    (v : Esquina n d k) : k≤H := by
  by_contra! u
  obtain ⟨x,l,e⟩ := v.1
  obtain ⟨j,w,c,t⟩ := espera h a b l
  obtain ⟨r,q⟩ := Nat.exists_eq_add_of_le (w.trans u.le)
  have g : Cita n d r := ⟨_,t,by rw [←sumar,←q,e]⟩
  exact (show r<k by omega).ne (v.2 d le_rfl r (by omega) g).2

theorem corta_real (h : 2≤H) (a : 1<n) (b : ∀x,1<x → x<n → Baja H x)
    (v : Dentro n D K) : Dentro n D (min K H) := by
  obtain ⟨d,l,k,u,w⟩ := (por_esquinas ..).mp v
  exact ⟨d,l,k,le_min u (recorta h a b w),w.1⟩

end CodexBAvocetasComoAcortarLaEsperaDeUnSocioReal
#print axioms CodexBAvocetasComoAcortarLaEsperaDeUnSocioReal.espera
#print axioms CodexBAvocetasComoAcortarLaEsperaDeUnSocioReal.recorta
#print axioms CodexBAvocetasComoAcortarLaEsperaDeUnSocioReal.corta_real
