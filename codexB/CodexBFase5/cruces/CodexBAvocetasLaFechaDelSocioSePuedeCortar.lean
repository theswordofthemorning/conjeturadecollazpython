import CodexBAvocetasLaMatrizDePrefijosYSufijos

/- Codex B · R1516 · Avocetas. Al cortar la espera del rival en H, todo falso ganador en fecha d tiene destino en el futuro de la imagen H del intervalo original. -/
namespace CodexBAvocetasLaFechaDelSocioSePuedeCortar
open Salidas (T iterar sumar)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasCuantoPuedeCubrirUnaFamilia (Visitan cubre)
open CodexBAvocetasDosListasParaElMismoDestino (conPlazo libres con sin)
open CodexBAvocetasLaImagenDeBloquesEnteros (mapa)
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo)
open CodexBAvocetasMenosDeLaMitadEnLaImagenPosterior (cotas ahorro)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
variable {P R U₀ X₀ Z₀ : Finset ℕ}

def Espera (d H n : ℕ) := ∀x,x<n → ∀k,k≤H → iterar k x≠iterar d n

open Classical in
noncomputable def provisionales (d H N : ℕ) := (Ico 1 N).filter (Espera d H)

noncomputable def errores (d H N : ℕ) := provisionales d H N \ libres d N

theorem prueba : n∈provisionales d H N ↔ (0<n ∧ n<N) ∧ Espera d H n := by
  simp [provisionales,Nat.succ_le_iff]

theorem firme (d H N : ℕ) : libres d N⊆provisionales d H N := by
  intro n a
  obtain ⟨t,h⟩ := sin.mp a
  exact prueba.mpr ⟨t,fun _ u _ _=>h _ u _⟩

theorem distancia (d H N : ℕ) :
    (provisionales d H N).card=(libres d N).card+(errores d H N).card := by
  rw [errores,card_sdiff_of_subset (firme ..),Nat.add_sub_of_le (card_le_card (firme ..))]

theorem llega (a : n∈errores d H N) :
    ∃y∈mapa H N,∃j,iterar j y=iterar d n := by
  obtain ⟨t,l⟩ := mem_sdiff.mp a
  obtain ⟨u,h⟩ := prueba.mp t
  have v : ¬Solo d n := fun g=>l (sin.mpr ⟨u,g⟩)
  unfold Solo at v
  push Not at v
  obtain ⟨x,b,k,e⟩ := v
  have z : H≤k := le_of_not_gt fun g=>h x b k g.le e
  exact ⟨iterar H x,mem_image.mpr ⟨x,mem_range.mpr (b.trans u.2),rfl⟩,
    k-H,by rw [←sumar,Nat.add_sub_of_le z];exact e⟩

end CodexBAvocetasLaFechaDelSocioSePuedeCortar
#print axioms CodexBAvocetasLaFechaDelSocioSePuedeCortar.prueba
#print axioms CodexBAvocetasLaFechaDelSocioSePuedeCortar.firme
#print axioms CodexBAvocetasLaFechaDelSocioSePuedeCortar.distancia
#print axioms CodexBAvocetasLaFechaDelSocioSePuedeCortar.llega
