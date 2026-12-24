import CodexBLaCotaQueViajaConElIntervalo

/- Codex B · R458. En cualquier trozo finito del grafo del atajo, cada bifurcación y cada origen alcanzado resta una salida. La identidad vale también con ciclos. -/
namespace CodexBContarAristasEnLugarDeParejas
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


def bifurca (B : Finset ℕ) :=
  (B.image T).filter fun z=>1<#(B.filter fun x=>T x=z)
def enlaces (S B : Finset ℕ) := (S∩B.image T)∪bifurca B
def finales (S B : Finset ℕ) := (S∪B.image T) \ B

theorem dos (z : ℕ) (B : Finset ℕ) : #(B.filter fun x=>T x=z)≤2 := by
  by_contra! e
  obtain ⟨x,l,y,h,u,t,a,b,c⟩ := two_lt_card.mp e
  have f := (mem_filter.mp l).2
  have g := (mem_filter.mp h).2
  have k := (mem_filter.mp t).2
  exact (CodexBTriangulacionPorCapas.bifurca (f.trans g.symm) (f.trans k.symm)).elim
    a (fun v=>v.elim b c)

theorem es_bifurca : z∈bifurca B ↔ ∃ x∈B, ∃ y∈B, x≠y ∧ T x=z ∧ T y=z := by
  rw [bifurca,mem_filter,one_lt_card]
  constructor
  · rintro ⟨_,x,l,y,t,e⟩
    obtain ⟨a,b⟩ := mem_filter.mp l
    obtain ⟨c,d⟩ := mem_filter.mp t
    exact ⟨x,a,y,c,e,b,d⟩
  rintro ⟨x,l,y,t,e,a,b⟩
  exact ⟨mem_image.mpr ⟨x,l,a⟩,x,mem_filter.mpr ⟨l,a⟩,y,mem_filter.mpr ⟨t,b⟩,e⟩

theorem aristas (B : Finset ℕ) : #(B.image T)+#(bifurca B)=#B := by
  rw [bifurca,card_eq_sum_ones (B.image T),card_filter,←sum_add_distrib,card_eq_sum_card_image T B]
  apply sum_congr rfl
  intro z l
  obtain ⟨x,h,e⟩ := mem_image.mp l
  have t := dos z B
  have p : 0<#(B.filter fun i=>T i=z) := card_pos.mpr ⟨x,mem_filter.mpr ⟨h,e⟩⟩
  split <;> omega

theorem separados (p : Viajeros S) (B : Finset ℕ) : Disjoint (S∩B.image T) (bifurca B) := by
  rw [disjoint_left]
  intro z l t
  obtain ⟨x,_,y,_,u,v,w⟩ := es_bifurca.mp t
  have r := CodexBCadaVecinoAportaUnaUveDistinta.dos (v.trans w.symm) u
  rw [v] at r
  exact CodexBEntradaPorCapa.resto (p z (mem_inter.mp l).1) r

theorem cuenta (p : Viajeros S) (h : B⊆S∪B.image T) :
    #(enlaces S B)+#(finales S B)=#S := by
  have a := aristas B
  have b := card_union_add_card_inter S (B.image T)
  have c := card_sdiff_add_card_eq_card h
  rw [enlaces,card_union_of_disjoint (separados p B), finales]
  omega

end CodexBContarAristasEnLugarDeParejas
#print axioms CodexBContarAristasEnLugarDeParejas.dos
#print axioms CodexBContarAristasEnLugarDeParejas.es_bifurca
#print axioms CodexBContarAristasEnLugarDeParejas.aristas
#print axioms CodexBContarAristasEnLugarDeParejas.separados
#print axioms CodexBContarAristasEnLugarDeParejas.cuenta
