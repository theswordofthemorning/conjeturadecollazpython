import CodexBLasUvesQueYaExistenEnLaVentana

/- Codex B · R462. Todo valor de primera V de dos viajeros distintos de los 6800 padres es ajeno a cualquier ciclo, conocido o hipotético. -/
namespace CodexBNingunaPrimeraUveEsPeriodica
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
open CodexBLasUvesQueYaExistenEnLaVentana (para vistas abiertas hasta cabe seguros tiempo limite)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


theorem adelante (p : Periodico x) (k : ℕ) : Periodico (iterar k x) := by
  obtain ⟨n,l,h⟩ := p
  exact ⟨n,l,by rw [←sumar,add_comm,sumar,h]⟩

theorem previo (p : Periodico z) : ∃ x, T x=z ∧ Periodico x := by
  obtain ⟨n,l,h⟩ := p
  cases n with
  | zero => omega
  | succ n => exact ⟨_,(paso z n).symm.trans h,adelante ⟨_,l,h⟩ n⟩

theorem libre (p : ¬Periodico (iterar k x)) : SinVuelta x k := by
  intro i l j t e
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le t.le
  rw [sumar] at e
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l.le
  rw [sumar] at p
  exact p (adelante ⟨n,by omega,e.symm⟩ u)

theorem ajeno (h : SinVuelta x k) (l : i<k) : ¬Periodico (iterar i x) := by
  rintro ⟨n,t,e⟩
  exact h i l (i+n) (by omega) (by rw [sumar,e])

theorem solo_antes (h : w∈pasos S (para k)) : ¬Periodico w := by
  obtain ⟨x,u,i,l,rfl⟩ := sale.mp h
  exact ajeno (seguros S k x u) l

theorem ninguno (p : Viajeros S) (h : z∈vistas S k) : ¬Periodico z := by
  intro f
  obtain ⟨x,t,g⟩ := previo f
  rcases mem_union.mp h with l|l
  · obtain ⟨u,b⟩ := mem_inter.mp l
    obtain ⟨y,a,e⟩ := mem_image.mp b
    have d : x≠y := fun w=>solo_antes a (w ▸ g)
    have r := CodexBCadaVecinoAportaUnaUveDistinta.dos (t.trans e.symm) d
    rw [t] at r
    exact CodexBEntradaPorCapa.resto (p z u) r
  obtain ⟨a,u,b,v,r,w,m⟩ := es_bifurca.mp l
  rcases CodexBTriangulacionPorCapas.bifurca (t.trans w.symm) (t.trans m.symm) with e|e|e
  · exact solo_antes u (e ▸ g)
  · exact solo_antes v (e ▸ g)
  exact r e

theorem global (p : Viajeros S) (h : z∈uves S) : ¬Periodico z := by
  obtain ⟨k,t⟩ := CodexBLasUvesQueYaExistenEnLaVentana.todas.mp h
  exact ninguno p t

theorem primera (p : viajero x) (q : viajero y) (d : x≠y) (e : Comun x y i j) :
    ¬Periodico (iterar i x) := by
  have h : Viajeros {x,y} := by
    intro w t
    simp only [mem_insert,mem_singleton] at t
    rcases t with rfl|rfl <;> assumption
  exact global h ⟨x,by simp,y,by simp,d,i,j,e,rfl⟩

end CodexBNingunaPrimeraUveEsPeriodica
#print axioms CodexBNingunaPrimeraUveEsPeriodica.adelante
#print axioms CodexBNingunaPrimeraUveEsPeriodica.previo
#print axioms CodexBNingunaPrimeraUveEsPeriodica.libre
#print axioms CodexBNingunaPrimeraUveEsPeriodica.ajeno
#print axioms CodexBNingunaPrimeraUveEsPeriodica.solo_antes
#print axioms CodexBNingunaPrimeraUveEsPeriodica.ninguno
#print axioms CodexBNingunaPrimeraUveEsPeriodica.global
#print axioms CodexBNingunaPrimeraUveEsPeriodica.primera
