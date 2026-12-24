import CodexBAvocetasElPlazoParaVisitarTodasLasCeldas

/- Codex B · R1823 · Avocetas. Dos extremos cualesquiera dan una cota inferior. Si alcanzan la separación común, el plazo es exacto incluso tras omitir un inicio arbitrario. -/
namespace CodexBAvocetasLaParejaQueImpideReducirElPlazo
open Finset
open CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito (Grupo encadena)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor inverso fase rango)
open CodexBAvocetasDosCortesNuevosEnCadaPaso (rejilla estan origen)
open CodexBAvocetasLasLetrasIdentificanCadaCeldaDeLaParticion (Clave acuerdan acuerdo acota encuentra)
open CodexBAvocetasLaCuentaDeLasPalabrasDesdeCualquierFecha (Desde Exacta cuenta frecuente)
open CodexBAvocetasLaClaveBastaParaCopiarTodaLaTabla (Tabla misma)
open CodexBAvocetasCadaTablaPermiteRecuperarSuClave (exacta cuenta_tablas)
open CodexBAvocetasElNumeroExactoDeBloquesDeCualquierLargo (bloque juntar lectura_completa equivalente tres cuenta_bloques)
variable {h i j k n p q r s t B H L P : ℕ}
variable {X : Type}
open CodexBAvocetasTodaLaListaVuelvePeroSinPeriodoComun (todos calendario rompe sin_periodo)
open CodexBAvocetasDosPuntosQueNuncaSeAlcanzanEntreSi (rev)
open CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo (Ajuste)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho inferior)
open CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza (techo alcanza)
open CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque (por_debajo)
variable {d e a b : ℕ}
variable {α β θ η ω δ : ℚ}
open CodexBAvocetasCompararCadaCorteSoloConLosDosPrimeros (Reserva cabe sube separa mueve)
open CodexBAvocetasElPlazoParaVisitarTodasLasCeldas (Cubre intervalo protege cubierta)

theorem estrecho (u : α∈insert (1/3) (rejilla h)) (v : β∈rejilla h)
    (l : α<β) (t : Grupo (rejilla h) β (fase j)) : Dentro α β j := by
  refine ⟨?_,(t _ v).mp le_rfl⟩
  rcases mem_insert.mp u with rfl|s
  · exact (rango j).1
  exact not_le.mp (mt (t _ s).mpr l.not_ge)

theorem necesario {f : ℕ → X} (e : Exacta B h f)
    (u : α∈insert (1/3) (rejilla h)) (v : β∈rejilla h) (l : α<β)
    (z : Ancho α β a r b s) (g : Cubre B f L) : techo α β a r b s≤L := by
  have h₁ : Intervalo α β := by
    refine ⟨?_,l,(estan v).2⟩
    rcases mem_insert.mp u with rfl|t
    · exact le_rfl
    exact (estan t).1.le
  obtain ⟨_,y⟩ := encuentra v
  obtain ⟨p,t,_,w⟩ := y B
  obtain ⟨_,_,a₁⟩ := alcanza h₁ z
  obtain ⟨i,n,_,_,m⟩ := a₁ B
  obtain ⟨j,o,d,r₁⟩ := g p t (i+1) (by omega)
  have c := acuerdo.mp ((e p j t (by omega)).mp r₁.symm)
  have x := estrecho u v l (encadena w c)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show i≤j by omega)
  exact le_of_not_gt (fun a₂=>m.2.2 k (by omega) (by omega) x)

theorem exacto {f : ℕ → X} (e : Exacta B h f)
    (u : α∈insert (1/3) (rejilla h)) (v : β∈rejilla h) (l : α<β)
    (z : Ancho α β a r b s) (g : ∀x∈rejilla h,Reserva (β/α) x) :
    Cubre B f L ↔ techo α β a r b s≤L := by
  have t : 0<α := by
    rcases mem_insert.mp u with rfl|k
    · norm_num
    linarith [(estan k).1]
  have p : 1<β/α := (lt_div_iff₀ t).mpr (by linarith)
  exact ⟨necesario e u v l z,cubierta e p g z⟩

end CodexBAvocetasLaParejaQueImpideReducirElPlazo
#print axioms CodexBAvocetasLaParejaQueImpideReducirElPlazo.estrecho
#print axioms CodexBAvocetasLaParejaQueImpideReducirElPlazo.necesario
#print axioms CodexBAvocetasLaParejaQueImpideReducirElPlazo.exacto
