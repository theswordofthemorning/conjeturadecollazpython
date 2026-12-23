import CodexBLecturaDeLosNiveles

/- Codex B · El selector de llegadas en los cinco niveles
   garantiza la minimalidad en la ventana de dieciséis. -/
namespace CodexBDestinoDeLosNiveles
open Salidas (T iterar)
open Reinicios (peso)
open CodexBCincoNiveles (serie previo resto especial once nivel huella corta_de_serie)
open CodexBLecturaDeLosNiveles (excluye impide revisa todos fila)
open CodexBEncuentroDieciseis (viajero minima limite)
open CodexBResiduoTrazo (modulo expresa)
open CodexBAccesoCita (ley orden)
open CodexBFormulaDeCita (tres dos)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x z g j h n : ℕ}
set_option maxHeartbeats 1200000

def seis (x : ℕ) := ∃ g<81, once g=true ∧ x%59049=huella g ∧ (x+1)%2^(nivel g+2)=0
def destino (x : ℕ) := serie x=true ∨ especial x ∨ seis x

theorem resto_seis (a : seis x) : x%729=330 := by
  obtain ⟨g,_,_,e,_⟩ := a
  unfold huella at e
  omega

theorem tritos (u : x=z+modulo j 2*3^h*n) : x ≡ z [MOD 3^(h+2)] := by
  rw [u,modulo,show 2^j*3^2*3^h*n=3^(h+2)*(2^j*n) by rw [pow_add];ring]
  exact Nat.add_mul_mod_self_left _ _ _

theorem no_choca (a : destino x) (u : x=z+modulo j 2*3^h*n)
    (l : 4≤h) (t : excluye z h j=true) : False := by
  have c : x%729=z%729 := tres u l
  have b := tritos u
  rw [excluye,decide_eq_true_eq] at t
  rcases a with e|e|e
  · have v := corta_de_serie e
    rw [previo,c] at v
    obtain ⟨i,d⟩ := t.1 v
    have f : x%2187=z%2187 := b.of_dvd (pow_dvd_pow 3 (by omega : 7≤h+2))
    rw [serie,f] at e
    exact Bool.false_ne_true (d.symm.trans e)
  · have v := e.1
    rw [resto,c] at v
    obtain ⟨i,d⟩ := t.2.1 v
    have f : x%19683=z%19683 := b.of_dvd (pow_dvd_pow 3 (by omega : 9≤h+2))
    apply d
    rwa [especial,resto,c,f] at e
  have k := t.2.2 (c.symm.trans (resto_seis e))
  obtain ⟨g,m,v,w,d⟩ := e
  have r := List.all_eq_true.mp k _ (List.mem_range.mpr m)
  rw [impide,decide_eq_true_eq] at r
  have a1 : x ≡ huella g [MOD 3^10] :=
    Eq.trans w (Nat.mod_eq_of_lt (by unfold huella;omega : huella g<59049)).symm
  have a2 := b.symm.of_dvd (pow_dvd_pow 3 (min_le_right 10 (h+2)))
  apply r v (a2.trans (a1.of_dvd (pow_dvd_pow 3 (min_le_left _ _))))
  have f := ((dos (v:=3^h*n) (by rwa [←mul_assoc] : x=z+modulo j 2*(3^h*n))).symm.add_right 1)
  have f1 := f.of_dvd (pow_dvd_pow 2 (min_le_left j (nivel g+2)))
  exact Eq.trans f1 (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 (min_le_right j (nivel g+2))).trans
    (Nat.dvd_of_mod_eq_zero d)))

theorem conserva (p : viajero x) (a : destino x) : minima x := by
  apply (CodexBDosVecinos.minimo p).mpr
  intro j l y q e
  obtain ⟨u,v⟩ := ley l p q rfl rfl e
  have f := limite p q (orden l p q e) l e
  have h := (expresa
    (Nat.mod_lt x (by unfold modulo;positivity) : x%modulo j 2<modulo j 2) rfl).1
  rw [h,(expresa (J:=16) (K:=2) (r:=y%589824) (Nat.mod_lt y (by decide)) (x:=y) rfl).1] at f
  have g : revisa (y%589824)=true := List.all_eq_true.mp todos _ q
  have m := List.all_eq_true.mp g j (List.mem_range.mpr (by omega))
  rw [fila,u] at m
  exact no_choca a v (by omega) m

end CodexBDestinoDeLosNiveles
#print axioms CodexBDestinoDeLosNiveles.no_choca
#print axioms CodexBDestinoDeLosNiveles.conserva
