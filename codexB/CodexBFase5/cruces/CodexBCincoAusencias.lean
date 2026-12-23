import CodexBUnHuecoPorDestino

/- Codex B · Cinco subfamilias de origen y una subfamilia de
   destinos. A peso 19 no hay ningún testigo a ninguna fecha.
   A peso 20 se pueden pedir todos a la vez desde cierto plazo. -/
namespace CodexBCincoAusencias
open Salidas (T iterar)
open Reinicios (peso)
open CodexBSemillaDeProgresion (B)
open CodexBImagenExacta (imagen destinos)
attribute [local irreducible] T iterar peso
variable {a x z N j : ℕ}
set_option maxHeartbeats 2000000

def cinco (a : ℕ) := a=4194303 ∨ a=18546687 ∨ a=23330815 ∨
  a=32899071 ∨ a=37683199

theorem corte (h : cinco a) : a<B 16 2 73 ∧
    peso 16 a+3=19 ∧ iterar 16 a ≡ 0 [MOD 73] := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem ausente (h : cinco a) (m : x%43057152=a)
    (g : 2^j ≡ z [MOD 27]) (u : 2^j*72 ≡ z [MOD 73])
    (p : peso N x=19) : iterar N x≠z := by
  intro e
  have w := CodexBTrazo.cota N x
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 16≤N)
  obtain ⟨_,b,v⟩ := corte h
  have y : 0<x := by
    by_contra! t
    rw [show x=0 by omega,Nat.zero_mod] at m
    unfold cinco at h
    omega
  exact CodexBUnHuecoPorDestino.permanente b g u v L 2 ⟨x,y,m,p,e⟩

theorem ejemplo (h : cinco a) (n m N : ℕ) (p : peso N (a+43057152*n)=19) :
    iterar N (a+43057152*n)≠8831+1971*m := by
  have l : a<43057152 := (corte h).1
  apply ausente h (j:=1) _ _ _ p
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  · unfold Nat.ModEq;omega
  unfold Nat.ModEq;omega

theorem via (n m N : ℕ)
    (p : peso N (65535+589824*(7+73*n))=19) :
    iterar N (65535+589824*(7+73*n))≠T (5887+589824*(73*m)) := by
  have t : T (5887+589824*(73*m))=8831+1971*(32768*m) := by
    unfold T;split <;> omega
  rw [t]
  rw [show 65535+589824*(7+73*n)=4194303+43057152*n by ring] at p ⊢
  exact ejemplo (a:=4194303) (.inl rfl) n (32768*m) N p

theorem veinte : ∃ N₀, ∀ N≥N₀, ∀ a, cinco a →
    imagen a 43057152 N 20=destinos := by
  obtain ⟨n,t⟩ := (CodexBRelojDeSetentaYTres.laboratorio (by decide : 0<20)).mpr le_rfl
  exact ⟨n,fun N e _ h=>t N e _ (corte h).1⟩

end CodexBCincoAusencias
#print axioms CodexBCincoAusencias.corte
#print axioms CodexBCincoAusencias.ausente
#print axioms CodexBCincoAusencias.ejemplo
#print axioms CodexBCincoAusencias.via
#print axioms CodexBCincoAusencias.veinte
