import CodexBPruebaDeTarjetas

/- Codex B · Desde la red completa de 44 basta dar una fecha más
   a una subfamilia de 28 bits en cada uno de 18 padres distintos. -/
namespace CodexBBastanDieciocho
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBPuestoLigero (ligero)
open CodexBTarjetas45
open CodexBValidaTarjetas (cumple saca)
open CodexBArbolDeTarjetas (bits todos coincide)
open CodexBFranjasTernarias (uno bit_uno bit_liston)
open CodexBSemillaLigera (M)
open CodexBRedConRelevos (grupo releva misma dentro)
open CodexBRedReducida45 (banda conecta basta_uno)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] bits fichas Salidas.T iterar QuinceMenos.pendientes
variable {x y z w i : ℕ}

def fina (w i : ℕ) :=
  banda ligero 44 w i ∨ ∃ a∈fichas, ∃ n, w=a.w n ∧ (i=16+a.d ∨ i=17+a.d)
def elegida (w : ℕ) := ∃ a∈finales, ∃ n, w=a.w n
def red (w i : ℕ) := i≤44 ∨ (i=45 ∧ elegida w)

theorem alcanzado (h : z%3≠0) : cumple z := by
  have u : (uno M).testBit (z%M)=true := bit_uno.mpr (Nat.mod_lt _ (by decide))
  have t := (congrArg (fun x=>Nat.testBit x (z%M)) todos).trans u
  simp only [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true] at t
  rcases t.1 with (g|g)|g
  · exact Or.inl (CodexBAlcanceLigero.visita (by decide : 27≤28) g)
  · rw [coincide] at g
    exact saca CodexBPruebaDeTarjetas.todas g
  have v := bit_liston g
  rw [Nat.mod_mod_of_dvd _ (by decide : 3∣M)] at v
  omega

theorem relevos : releva fina := by
  intro z l
  rcases alcanzado l with ⟨w,p,j,a,e⟩|⟨a,p,h⟩
  · exact ⟨w,p.1,16+j,Or.inl ⟨p,by omega,by omega⟩,Or.inl ⟨p,by omega,by omega⟩,e⟩
  let n := z/3^a.h
  exact ⟨a.w n,viaja p n,16+a.d,
    Or.inr ⟨a,p,n,rfl,Or.inl rfl⟩,
    Or.inr ⟨a,p,n,rfl,Or.inr (by omega)⟩,cubre p h⟩

theorem incluye (w i : ℕ) (h : conecta fina w i) : red w i := by
  rcases h with h|h|⟨a,p,n,t,e⟩
  · exact Or.inl (by omega)
  · exact Or.inl h.2.2
  rw [fichas,List.mem_append] at p
  rcases p with f|f
  · have b := fin f
    by_cases r : i≤44
    · exact Or.inl r
    exact Or.inr ⟨by omega,a,f,n,t⟩
  have b := antes f
  exact Or.inl (by omega)

theorem misma_fina (p : viajero x) (q : viajero y) :
    grupo (conecta fina) x y ↔ Identicos x y := basta_uno relevos p q

theorem basta (p : viajero x) (q : viajero y) :
    grupo red x y ↔ Identicos x y :=
  ⟨misma,fun h=>dentro incluye ((misma_fina p q).mpr h)⟩

theorem padres_activos (h : red w 45) : w%589824∈padres := by
  rcases h with f|⟨_,a,p,n,rfl⟩
  · omega
  have t : a∈fichas := by rw [fichas];exact List.mem_append.mpr (Or.inl p)
  rw [residuo t,padres]
  exact List.mem_map.mpr ⟨a,p,rfl⟩

end CodexBBastanDieciocho
#print axioms CodexBBastanDieciocho.alcanzado
#print axioms CodexBBastanDieciocho.misma_fina
#print axioms CodexBBastanDieciocho.basta
#print axioms CodexBBastanDieciocho.padres_activos
