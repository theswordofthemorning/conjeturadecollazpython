import CodexBLaPrimeraUveAntesDeLaFecha

/- Codex B · R461. La ventana de k pasos contiene exactamente las primeras V de fechas a lo sumo k al detener cada camino en su primera entrada periódica. -/
namespace CodexBLasUvesQueYaExistenEnLaVentana
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBLaPrimeraUveEntreTodosLosDesfases (Comun)
open CodexBLasUvesAntesDeTodaVuelta (SinVuelta alinea)
open CodexBUnaUveMenosQueSemillas (Viajeros uves simetria)
open CodexBLaRelacionDePrimerEncuentro (Juntas previa)
open CodexBElPrecioDeUnCicloDesconocido (Periodico corte propiedades invierte)
open CodexBUnaCajaEnCualquierAltura (Caja Mucho alto bajo)
open CodexBLosPesosEnUnaSolaCoordenada (sitio sitio_menor llegan)
open CodexBLaCotaQueViajaConElIntervalo (junta_cotas traslada)
open CodexBElDeficitQueNuncaDisminuye (grupos total crece)
open CodexBContarAristasEnLugarDeParejas (bifurca enlaces finales es_bifurca)
open CodexBDeCadaAristaASuOrigen (pasos destino sale llega visita ultima frontera conserva)
open CodexBLaPrimeraUveAntesDeLaFecha (Admisibles Pronta certeza detecta exacta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


noncomputable def para (k x : ℕ) := corte x k
noncomputable def vistas (S : Finset ℕ) (k : ℕ) := enlaces S (pasos S (para k))
noncomputable def abiertas (S : Finset ℕ) (k : ℕ) := finales S (pasos S (para k))

theorem hasta (x k : ℕ) : para k x≤k := (propiedades x k).1

theorem cabe (l : i≤k) (t : SinVuelta x i) : i≤para k x := by
  by_contra! u
  unfold para at u
  rcases (propiedades x k).2.2 with h|⟨d,h,e⟩
  · omega
  exact t _ u (corte x k+d) (by omega) (by rw [sumar,e])

theorem seguros (S : Finset ℕ) (k : ℕ) : Admisibles S (para k) :=
  fun x _=>(propiedades x k).2.1

theorem tiempo : w∈vistas S k ↔ Pronta S (fun _=>k) w := by
  rw [vistas,exacta (seguros S k)]
  constructor
  · rintro ⟨x,l,y,t,h,i,a,j,b,e,f⟩
    exact ⟨x,l,y,t,h,i,a.trans (hasta ..),j,b.trans (hasta ..),e,f⟩
  rintro ⟨x,l,y,t,h,i,a,j,b,e,f⟩
  exact ⟨x,l,y,t,h,i,cabe a (previa e),j,cabe b (previa (simetria e)),e,f⟩

theorem total (p : Viajeros S) (k : ℕ) : #(vistas S k)+#(abiertas S k)=#S :=
  conserva p (para k)

theorem sube (S : Finset ℕ) (l : i≤j) : vistas S i⊆vistas S j := by
  intro w h
  obtain ⟨x,u,y,v,t,a,f,b,g,e,k⟩ := tiempo.mp h
  exact tiempo.mpr ⟨x,u,y,v,t,a,f.trans l,b,g.trans l,e,k⟩

theorem todas : w∈uves S ↔ ∃ k, w∈vistas S k := by
  constructor
  · rintro ⟨x,u,y,v,t,a,b,e,h⟩
    exact ⟨max a b,tiempo.mpr ⟨x,u,y,v,t,a,le_max_left ..,b,le_max_right ..,e,h⟩⟩
  rintro ⟨k,h⟩
  obtain ⟨x,u,y,v,t,a,_,b,_,e,f⟩ := tiempo.mp h
  exact ⟨x,u,y,v,t,a,b,e,f⟩

theorem limite (p : Viajeros S) (k : ℕ) : grupos S≤#(abiertas S k) := by
  obtain ⟨h,_⟩ := CodexBLaFormulaParaCualquierMuestra.descompone p
  have u := Set.ncard_le_ncard (show (↑(vistas S k):Set ℕ)⊆uves S from
    fun _ t=>todas.mpr ⟨k,t⟩) h
  rw [Set.ncard_coe_finset] at u
  have := CodexBElDeficitQueNuncaDisminuye.total p
  have := total p k
  omega

end CodexBLasUvesQueYaExistenEnLaVentana
#print axioms CodexBLasUvesQueYaExistenEnLaVentana.hasta
#print axioms CodexBLasUvesQueYaExistenEnLaVentana.cabe
#print axioms CodexBLasUvesQueYaExistenEnLaVentana.seguros
#print axioms CodexBLasUvesQueYaExistenEnLaVentana.tiempo
#print axioms CodexBLasUvesQueYaExistenEnLaVentana.total
#print axioms CodexBLasUvesQueYaExistenEnLaVentana.sube
#print axioms CodexBLasUvesQueYaExistenEnLaVentana.todas
#print axioms CodexBLasUvesQueYaExistenEnLaVentana.limite
