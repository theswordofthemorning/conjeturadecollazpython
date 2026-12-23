import CodexBBola31483

/- Codex B · Perfil de radio finito. Determina todos los vértices,
   su orden, los enlaces internos y el reloj entre los consecutivos.
   Se marcan también las dos redes en que están aislados. -/
namespace CodexBPerfil31483
open CodexBPrueba31483 CodexBDosRectas17 CodexBRedDePlazo CodexBCancelacion17
open CodexBSegmento31483 CodexBRedesEn31483 CodexBPasoEn31483
open CodexBPrefijo31483 CodexBBola31483 CodexBDosSubfamilias17
open Salidas (iterar)
variable {n u v m k i j r q : ℕ}

def F (n i : ℕ) := (177147^i*LA n/131072^i-1230)/46075
def X (n i : ℕ) := A (F n i)

theorem calculo (p : tramo i n v) : F n i=v := by
  have c := vecesA.mp p
  unfold F
  rw [←c,Nat.mul_div_cancel_left _ (by positivity),LA]
  omega

theorem observa (p : tramo k n m) (d : i≤k) : tramo i n (F n i) := by
  obtain ⟨v,g,_⟩ := corta p d
  rwa [calculo g]

structure Perfil (n r : ℕ) : Prop where
  inicial : X n 0=A n
  todos : ∀ y, bola (A n) r y ↔ ∃ i≤r, y=X n i
  ordenados : ∀ i≤r, ∀ j≤r, X n i≤X n j ↔ i≤j
  enlaces : ∀ i≤r, ∀ j≤r, paso (X n i) (X n j) ↔ j ≤ i+1 ∧ i≤j+1
  consecutivos : ∀ i<r, iterar 17 (X n i)=X n (i+1)
  anteriores : ∀ i≤r, quieto (F n i)

theorem perfil (p : tramo k n m) (l : n ≡ 0 [MOD 177147]) (d : r≤k) : Perfil n r := by
  constructor
  · rw [X,calculo (tramo.cero _)]
  · intro y
    rw [exacta p l d]
    constructor
    · rintro ⟨i,a,v,g,h⟩
      exact ⟨i,a,by rw [X,calculo g];exact h⟩
    rintro ⟨i,a,h⟩
    exact ⟨i,a,_,observa p (a.trans d),h⟩
  · exact fun _ a _ b=>orden (observa p (a.trans d)) (observa p (b.trans d))
  · exact fun _ a _ b=>arco (observa p (a.trans d)) (observa p (b.trans d)) l
  · intro i a
    rw [X,X,pasoA]
    exact contigua (observa p (by omega)) (observa p (by omega))
  intro i a
  have h := etiqueta (observa p (a.trans d)) l
  exact ⟨fun _=>aislado h,fun _=>aislado_16 h⟩

theorem arrastra (p : tramo i n v) (g : tramo i m u)
    (d : n ≡ m [MOD 2^(17*i)*q]) : v ≡ u [MOD q] := by
  induction p generalizing m u with
  | cero n =>
    cases g
    simpa only [mul_zero,pow_zero,one_mul] using d
  | @mas t k v p ih =>
    cases g with
    | mas b e =>
      rw [show 17*(k+1)=17+17*k by omega,pow_add,mul_assoc] at d
      have a := Nat.ModEq.mul_left_cancel' (by decide : (131072:ℕ)≠0)
        (d.add_left_cancel' 39158)
      exact ih e ((a.mul_left 177147).add_left 52923)

theorem mismos (p : tramo k n v) (g : tramo k m u)
    (h : n ≡ m [MOD 2^(17*r)*q]) (a : i≤r) (b : r≤k) :
    F n i ≡ F m i [MOD q] ∧ X n i ≡ X m i [MOD q] := by
  have e := arrastra (q:=q) (observa p (a.trans b)) (observa g (a.trans b))
    (h.of_dvd (mul_dvd_mul (pow_dvd_pow 2 (by omega)) (dvd_refl q)))
  exact ⟨e,(e.mul_left 1179648).add_left _⟩

end CodexBPerfil31483
#print axioms CodexBPerfil31483.calculo
#print axioms CodexBPerfil31483.perfil
#print axioms CodexBPerfil31483.mismos
