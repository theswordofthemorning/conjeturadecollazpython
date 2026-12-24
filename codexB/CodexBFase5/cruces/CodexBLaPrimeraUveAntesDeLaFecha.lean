import CodexBDeCadaAristaASuOrigen

/- Codex B · R460. Si cada tramo termina antes de dar una vuelta, una rama que llega a un origen o dos predecesores distintos atestiguan una primera V absoluta. -/
namespace CodexBLaPrimeraUveAntesDeLaFecha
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


variable {D : ℕ → ℕ}
def Admisibles (S : Finset ℕ) (D : ℕ → ℕ) := ∀ x∈S, SinVuelta x (D x)
def Pronta (S : Finset ℕ) (D : ℕ → ℕ) (w : ℕ) :=
  ∃ x∈S, ∃ y∈S, x≠y ∧ ∃ i≤D x, ∃ j≤D y, Comun x y i j ∧ iterar i x=w

theorem previas (p : Admisibles S D) (h : x∈S) (l : i≤D x) : SinVuelta x i :=
  fun _ t=>p x h _ (t.trans_le l)

theorem distintas (h : Comun x y (i+1) j) : x≠y := by
  rintro rfl
  have := h.2 0 0 rfl
  omega

theorem origen (l : SinVuelta x i) (v : iterar i x=y) : Comun x y i 0 := by
  have h : SinVuelta y 0 := fun a t=>by omega
  have t : iterar i x = iterar 0 y := by rw [iterar,v]
  refine ⟨t,fun a b e=>?_⟩
  have := alinea l h t e
  omega

theorem doble (l : SinVuelta x (i+1)) (t : SinVuelta y (j+1))
    (v : iterar (i+1) x = iterar (j+1) y) (p : iterar i x≠iterar j y) :
    Comun x y (i+1) (j+1) := by
  refine ⟨v,fun a b e=>?_⟩
  have h := alinea l t v e
  by_cases r : i+1≤a
  · omega
  obtain ⟨u,f⟩ := Nat.exists_eq_add_of_le (show a ≤ i by omega)
  have g : j=b+u := by omega
  exact (p (by rw [f,g,sumar,sumar,e])).elim

theorem certeza (p : Admisibles S D) (q : w∈enlaces S (pasos S D)) :
    Pronta S D w := by
  rcases mem_union.mp q with t|t
  · obtain ⟨h,v⟩ := mem_inter.mp t
    obtain ⟨x,l,i,a,e⟩ := llega.mp v
    have g := origen (previas p l (show i+1≤D x from a)) e
    exact ⟨x,l,w,h,distintas g,_,a,0,Nat.zero_le _,g,e⟩
  obtain ⟨u,l,v,t,h,f,g⟩ := es_bifurca.mp t
  obtain ⟨x,m,i,a,rfl⟩ := sale.mp l
  obtain ⟨y,r,j,b,rfl⟩ := sale.mp t
  have e : iterar (i+1) x = iterar (j+1) y := by rw [paso,paso,f,g]
  have k := doble (previas p m a) (previas p r b) e h
  exact ⟨x,m,y,r,distintas k,_,a,_,b,k,by rw [paso,f]⟩

theorem detecta (p : Pronta S D w) : w∈enlaces S (pasos S D) := by
  obtain ⟨x,l,y,t,h,i,a,j,b,e,rfl⟩ := p
  cases i with
  | zero =>
    rw [iterar]
    cases j with
    | zero => exact (h (by simpa only [iterar] using e.1)).elim
    | succ j =>
      exact mem_union_left _ (mem_inter.mpr ⟨l,llega.mpr
        ⟨y,t,j,b,by simpa only [iterar] using e.1.symm⟩⟩)
  | succ i =>
    cases j with
    | zero =>
      have r : iterar (i+1) x=y := by simpa only [iterar] using e.1
      exact mem_union_left _ (mem_inter.mpr ⟨r.symm ▸ t,llega.mpr ⟨x,l,i,a,rfl⟩⟩)
    | succ j =>
      have v : iterar i x≠iterar j y := by
        intro f
        have := e.2 _ _ f
        omega
      exact mem_union_right _ (es_bifurca.mpr ⟨_,sale.mpr ⟨x,l,i,a,rfl⟩,_,
        sale.mpr ⟨y,t,j,b,rfl⟩,v,(paso x i).symm,(paso y j).symm.trans e.1.symm⟩)

theorem exacta (p : Admisibles S D) : w∈enlaces S (pasos S D) ↔ Pronta S D w :=
  ⟨certeza p,detecta⟩

end CodexBLaPrimeraUveAntesDeLaFecha
#print axioms CodexBLaPrimeraUveAntesDeLaFecha.previas
#print axioms CodexBLaPrimeraUveAntesDeLaFecha.distintas
#print axioms CodexBLaPrimeraUveAntesDeLaFecha.origen
#print axioms CodexBLaPrimeraUveAntesDeLaFecha.doble
#print axioms CodexBLaPrimeraUveAntesDeLaFecha.certeza
#print axioms CodexBLaPrimeraUveAntesDeLaFecha.detecta
#print axioms CodexBLaPrimeraUveAntesDeLaFecha.exacta
