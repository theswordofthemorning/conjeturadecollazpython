import CodexBVeintisieteBits
import CodexBSetentaYCuatro

/- Codex B · Biyectamos las salidas con pares ordenados
   (padre final, sufijo). El recuento no enumera 2^27 índices. -/
namespace CodexBCuentaDeSalidas
open Salidas (T iterar)
open Reinicios (peso)
open CodexBArranque (P Padre)
open CodexBNudoDeV (En dentro)
open CodexBUltimoBrazo (V)
open CodexBEncuentroDieciseis (en)
open CodexBOncePasosDeV (sirve)
open CodexBCruceVeintisiete (por)
open CodexBDeCualquierPadreACualquiera (Cruce pasa)
open CodexBUnResiduoPorSalida (una separa)
open CodexBVeintisieteBits (tacha)
open CodexBInventarioDePesos (padres)
open CodexBCincoCopias (Valida)
open CodexBPadresAltos (todas sin_repeticiones)
open QuinceMenos (pendientes)
open Finset
open scoped Classical
attribute [local irreducible] T iterar peso pendientes
set_option maxHeartbeats 900000
variable {r s p q i : ℕ}

def W := pendientes.toFinset
def sufijos (p s : ℕ) := (List.range 2048).filter fun q=>decide (sirve p q (V s%27))
def pares (p : ℕ) : Finset (Σ _ : ℕ, ℕ) := W.sigma fun s=>(sufijos p s).toFinset
noncomputable def sale (r : ℕ) := (range (2^27)).filter (tacha r)

theorem mem_pares {a : Σ _ : ℕ, ℕ} :
    a∈pares p ↔ Padre a.1 ∧ sirve p a.2 (V a.1%27) := by
  simp only [pares,mem_sigma,W,List.mem_toFinset,Padre,sufijos,List.mem_filter,
    List.mem_range,decide_eq_true_eq]
  exact ⟨fun z=>⟨z.1,z.2.2⟩,fun z=>⟨z.1,z.2.1,z.2⟩⟩

theorem obtiene (h : Padre r) (a : Σ _ : ℕ, ℕ) (m : a∈pares (peso 16 r)) :
    ∃ u, u<2^27 ∧ (∀ i, (∃ x, por r a.1 a.2 (P r i) x) ↔ i%2^27=u) := by
  obtain ⟨g,b⟩ := mem_pares.mp m
  obtain ⟨u,e,_,_,_,l⟩ := una h g b
  exact ⟨u,e,l⟩

theorem cuenta (h : Padre r) : #(sale r)= #(pares (peso 16 r)) := by
  choose f g k using obtiene h
  have l (a : Σ _ : ℕ, ℕ) (m : a∈pares (peso 16 r)) :
      ∃ x, por r a.1 a.2 (P r (f a m)) x :=
    (k a m _).mpr (Nat.mod_eq_of_lt (g a m))
  symm
  apply card_bij f
  · intro a m
    obtain ⟨x,t⟩ := l a m
    exact mem_filter.mpr ⟨mem_range.mpr (g a m),x,pasa t (mem_pares.mp m).2⟩
  · intro a m b n e
    obtain ⟨x,u⟩ := l a m
    obtain ⟨y,v⟩ := l b n
    rw [e] at u
    obtain ⟨c,d⟩ := separa (mem_pares.mp m).2 u (mem_pares.mp n).2 v
    exact Sigma.ext d (heq_of_eq c)
  intro t z
  obtain ⟨p,x,b⟩ := mem_filter.mp z
  obtain ⟨q,c,d⟩ := (CodexBTodasLasSalidas.iff (dentro h t) (en b.menor)).mp b
  have m : (⟨x%589824,q⟩ : Σ _ : ℕ, ℕ) ∈ pares (peso 16 r) :=
    mem_pares.mpr ⟨(en b.menor).1,c⟩
  refine ⟨_,m,?_⟩
  exact ((k _ m t).mp ⟨x,d⟩).symm.trans (Nat.mod_eq_of_lt (mem_range.mp p))

def columnas : Finset ℕ := {0,1,3,6,7}

theorem columna (a : i∈columnas) : Valida i := by
  simpa [columnas,Valida] using a

theorem clases (s : ℕ) (m : s∈W) : s%9∈columnas := by
  have h : Padre s := List.mem_toFinset.mp m
  simpa [columnas] using (CodexBArranque.rasgo (todas h)).2.1

theorem cabeza (a : i∈columnas) : #(W.filter fun s=>s%9=i)=1360 := by
  have v : W.filter (fun s=>s%9=i)=(padres i).toFinset := by
    ext s
    simp [W,padres]
  have c : (padres i).Nodup := sin_repeticiones.filter _
  rw [v,List.toFinset_card_of_nodup c]
  exact CodexBSetentaYCuatro.completo (columna a)

end CodexBCuentaDeSalidas
#print axioms CodexBCuentaDeSalidas.cuenta
#print axioms CodexBCuentaDeSalidas.cabeza
