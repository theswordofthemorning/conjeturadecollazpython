import CodexBNingunaPrimeraUveEsPeriodica

/- Codex B · R463. Sin cortar por ciclos, los candidatos locales a primera V se separan exactamente en primeras V genuinas y puntos periódicos. -/
namespace CodexBSoloElCicloPuedeFingirUnaUve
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
open CodexBNingunaPrimeraUveEsPeriodica (adelante previo libre ajeno solo_antes ninguno)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


open scoped Classical
def candidatos (S : Finset ℕ) (k : ℕ) := enlaces S (pasos S fun _=>k)
def salidas (S : Finset ℕ) (k : ℕ) := finales S (pasos S fun _=>k)
noncomputable def vueltas (S : Finset ℕ) (k : ℕ) := (candidatos S k).filter Periodico

theorem ve (h : z∈vistas S k) : z∈candidatos S k :=
  detecta (tiempo.mp h)

theorem recorta (h : x∈pasos S fun _=>k) (g : ¬Periodico (T x)) : x∈pasos S (para k) := by
  obtain ⟨y,t,i,l,rfl⟩ := sale.mp h
  rw [←paso] at g
  exact sale.mpr ⟨y,t,i,cabe (show i+1≤k from l) (libre g),rfl⟩

theorem da (h : z∈candidatos S k) (g : ¬Periodico z) : z∈vistas S k := by
  rcases mem_union.mp h with l|l
  · obtain ⟨t,b⟩ := mem_inter.mp l
    obtain ⟨x,u,rfl⟩ := mem_image.mp b
    exact mem_union_left _ (mem_inter.mpr ⟨t,mem_image.mpr ⟨x,recorta u g,rfl⟩⟩)
  obtain ⟨x,u,y,v,d,t,b⟩ := es_bifurca.mp l
  exact mem_union_right _ (es_bifurca.mpr
    ⟨x,recorta u (by rwa [t]),y,recorta v (by rwa [b]),d,t,b⟩)

theorem diagnostico (p : Viajeros S) :
    z∈vistas S k ↔ z∈candidatos S k ∧ ¬Periodico z :=
  ⟨fun h=>⟨ve h,ninguno p h⟩,fun ⟨h,g⟩=>da h g⟩

theorem exacto (p : Viajeros S) (k : ℕ) :
    vistas S k=(candidatos S k).filter (fun z=>¬Periodico z) := by
  ext
  rw [diagnostico p,mem_filter]

theorem contabilidad (p : Viajeros S) (k : ℕ) :
    #(vistas S k)+#(vueltas S k)+#(salidas S k)=#S := by
  rw [exacto p,vueltas,add_comm (#(_ : Finset ℕ)) (#(_ : Finset ℕ)),card_filter_add_card_filter_not]
  exact conserva p (fun _=>k)

theorem residuo (p : Viajeros S) (k : ℕ) :
    #(abiertas S k)=#(vueltas S k)+#(salidas S k) := by
  have := contabilidad p k
  have := CodexBLasUvesQueYaExistenEnLaVentana.total p k
  omega

end CodexBSoloElCicloPuedeFingirUnaUve
#print axioms CodexBSoloElCicloPuedeFingirUnaUve.ve
#print axioms CodexBSoloElCicloPuedeFingirUnaUve.recorta
#print axioms CodexBSoloElCicloPuedeFingirUnaUve.da
#print axioms CodexBSoloElCicloPuedeFingirUnaUve.diagnostico
#print axioms CodexBSoloElCicloPuedeFingirUnaUve.exacto
#print axioms CodexBSoloElCicloPuedeFingirUnaUve.contabilidad
#print axioms CodexBSoloElCicloPuedeFingirUnaUve.residuo
