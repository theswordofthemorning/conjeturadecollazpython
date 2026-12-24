import CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen

/- Codex B · R1592 · Avocetas. Si una trayectoria no cae por debajo del origen hasta la fecha de interés, sus multiplicadores previos son al menos uno fuera del borde. Esto incluye al socio de una esquina. -/
namespace CodexBAvocetasLosPrefijosNecesariosEnUnaEsquina
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa origen)
open CodexBAvocetasElCocienteDeUnaDiferencia (Razon baja)
open CodexBAvocetasElCosteDePerderSinUnSocioMenor (cancela)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope)
open CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos (Superior)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo)
open CodexBAvocetasLaHipotesisDeRhinParaElCorte (Rhin)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (eje)
open CodexBAvocetasElResiduoDeLaImagenSigueDebajo (corto)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde separa largo grado)
open CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen (orden firme)

theorem siempre (h : borde H<n) (t : d≤H) (u : a≤n)
    (v : ∀j<d,0<j → n≤ iterar j a) : Previa d a := by
  intro j b
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases p : j=0
    · simp [p,peso]
    exact firme h (b.le.trans t) (fun i z=>ih i z (z.trans b)) u
      (v j b (Nat.pos_of_ne_zero p))

theorem socio (h : borde H<n) (t : k≤H) (p : Esquina n d k)
    (u : x<n) (e : iterar k x=iterar d n) : Previa k x := by
  apply siempre h t u.le
  intro j a b
  by_contra! c
  obtain ⟨r,v⟩ := Nat.exists_eq_add_of_le a.le
  have q : Cita n d r := ⟨_,c,by rw [←sumar,←v,e]⟩
  exact (show r<k by omega).ne (p.2 d le_rfl r (by omega) q).2

theorem propio (h : borde H<n) (t : D≤H) (p : ¬Dentro n D K) : Previa D n := by
  apply siempre h t le_rfl
  exact fun j b _=>le_of_not_gt fun q=>p ⟨j,b.le,0,Nat.zero_le _,eje.mpr q⟩

end CodexBAvocetasLosPrefijosNecesariosEnUnaEsquina
#print axioms CodexBAvocetasLosPrefijosNecesariosEnUnaEsquina.siempre
#print axioms CodexBAvocetasLosPrefijosNecesariosEnUnaEsquina.socio
#print axioms CodexBAvocetasLosPrefijosNecesariosEnUnaEsquina.propio
