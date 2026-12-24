import CodexBContarAristasEnLugarDeParejas

/- Codex B · R459. Al dibujar un tramo por origen, el conjunto de puntos desde los que se da un paso determina las salidas y los encuentros. -/
namespace CodexBDeCadaAristaASuOrigen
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


variable {D : ℕ → ℕ}
def pasos (S : Finset ℕ) (D : ℕ → ℕ) :=
  S.biUnion fun x=>(range (D x)).image (fun i=>iterar i x)

def destino (D : ℕ → ℕ) (x : ℕ) := iterar (D x) x

theorem sale : w∈pasos S D ↔ ∃ x∈S, ∃ i<D x, iterar i x=w := by
  simp only [pasos,mem_biUnion,mem_image,mem_range]

theorem llega : w∈(pasos S D).image T ↔
    ∃ x∈S, ∃ i<D x, iterar (i+1) x=w := by
  constructor
  · intro h
    obtain ⟨z,p,e⟩ := mem_image.mp h
    obtain ⟨x,u,i,l,rfl⟩ := sale.mp p
    exact ⟨x,u,i,l,by rw [paso,e]⟩
  rintro ⟨x,h,i,l,rfl⟩
  exact mem_image.mpr ⟨_,sale.mpr ⟨x,h,i,l,rfl⟩,(paso x i).symm⟩

theorem visita : w∈S∪(pasos S D).image T ↔
    ∃ x∈S, ∃ i≤D x, iterar i x=w := by
  rw [mem_union,llega]
  constructor
  · rintro (h|⟨x,u,i,l,e⟩)
    · exact ⟨w,h,0,Nat.zero_le _,by rw [iterar]⟩
    exact ⟨x,u,i+1,l,e⟩
  rintro ⟨x,h,i,l,rfl⟩
  cases i with
  | zero => left; rwa [iterar]
  | succ i => exact Or.inr ⟨x,h,i,l,rfl⟩

theorem todas (S : Finset ℕ) (D : ℕ → ℕ) :
    pasos S D⊆S∪(pasos S D).image T := by
  intro w h
  obtain ⟨x,u,i,l,e⟩ := sale.mp h
  exact visita.mpr ⟨x,u,i,l.le,e⟩

theorem ultima (S : Finset ℕ) (D : ℕ → ℕ) :
    finales S (pasos S D)⊆S.image (destino D) := by
  intro w h
  obtain ⟨t,p⟩ := mem_sdiff.mp h
  obtain ⟨x,u,i,l,e⟩ := visita.mp t
  rcases lt_or_eq_of_le l with g|rfl
  · exact (p (sale.mpr ⟨x,u,i,g,e⟩)).elim
  exact mem_image.mpr ⟨x,u,e⟩

theorem frontera (S : Finset ℕ) (D : ℕ → ℕ) :
    finales S (pasos S D)=S.image (destino D) \ pasos S D := by
  ext x
  constructor
  · exact fun t=>mem_sdiff.mpr ⟨ultima S D t,(mem_sdiff.mp t).2⟩
  intro h
  obtain ⟨t,p⟩ := mem_sdiff.mp h
  obtain ⟨w,u,e⟩ := mem_image.mp t
  exact mem_sdiff.mpr ⟨visita.mpr ⟨w,u,_,le_rfl,e⟩,p⟩

theorem conserva (p : Viajeros S) (D : ℕ → ℕ) :
    #(enlaces S (pasos S D))+#(finales S (pasos S D))=#S :=
  CodexBContarAristasEnLugarDeParejas.cuenta p (todas S D)

theorem cota (p : Viajeros S) (D : ℕ → ℕ) :
    #S≤#(enlaces S (pasos S D))+#(S.image (destino D)) := by
  have t := card_le_card (ultima S D)
  have l := conserva p D
  omega

end CodexBDeCadaAristaASuOrigen
#print axioms CodexBDeCadaAristaASuOrigen.sale
#print axioms CodexBDeCadaAristaASuOrigen.llega
#print axioms CodexBDeCadaAristaASuOrigen.visita
#print axioms CodexBDeCadaAristaASuOrigen.todas
#print axioms CodexBDeCadaAristaASuOrigen.ultima
#print axioms CodexBDeCadaAristaASuOrigen.frontera
#print axioms CodexBDeCadaAristaASuOrigen.conserva
#print axioms CodexBDeCadaAristaASuOrigen.cota
