import CodexBCartaEntera
import CodexBFilasDescenso

/- Codex B · Una carta que se repite en cualquier clase. Si el
   destino queda determinado por una sola carta de origen alto,
   todas las clases de enteros positivos se juntan. -/
namespace CodexBCartasEnCadaClase
open Salidas (iterar)
open Reinicios (peso)
open IgualdadIdentitaria
open Hienas
open CodexBIdentidad
open CodexBCartaEntera (carta Datos misma)
open CodexBOrdenDelMapa (limite)
attribute [local irreducible] Salidas.T iterar peso
variable {x y z M D a v : ℕ}

def fiable (D M x : ℕ) := ∀ y, 0<y → carta D M x=carta D M y →
    (Identicos x 1 ↔ Identicos y 1)

theorem copias (h : limite D≤x) (u : 0<M) (g : 0<v) (e : 0<z) (B L : ℕ) :
    let m := 6^D*M*v
    ∃ t>B, ∃ d w, ∀ i≤L,
      let y := x%m+m*(t+i)
      x<y ∧ B<y ∧ x ≡ y [MOD v] ∧ carta D M x=carta D M y ∧
      iterar d y = iterar d z ∧ peso d y=w ∧ Identicos y z := by
  let m := 6^D*M*v
  have b : 0<m := by unfold m;positivity
  obtain ⟨W,f⟩ := CodexBFilasDescenso.fase e b L (x+B) 0
  obtain ⟨d,H⟩ := f W le_rfl
  obtain ⟨t,q,_,j⟩ := H d le_rfl
  refine ⟨t,by omega,d,W,fun i l=>?_⟩
  let y := x%m+m*(t+i)
  have a : x+B<y := by
    have := Nat.le_mul_of_pos_left (t+i) b
    unfold y;omega
  have r : x ≡ y [MOD m] := by
    unfold y Nat.ModEq
    rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
  have c := j i l (x%m) (Nat.mod_lt _ b)
  exact ⟨show x<y by omega,show B<y by omega,r.of_dvd (dvd_mul_left _ _),
    misma h (show limite D≤y by omega) (r.of_dvd (dvd_mul_right _ _)),c.1,c.2,
    (shortcut _ _).mpr ⟨d,d,c.1⟩⟩

theorem copia (h : limite D≤x) (u : 0<M) (e : 0<z) (B : ℕ) :
    ∃ y, B<y ∧ carta D M x=carta D M y ∧ Identicos y z := by
  obtain ⟨_,_,_,_,t⟩ := copias h u (by decide : 0<1) e B 0
  obtain ⟨_,k,_,r,_,_,f⟩ := t 0 le_rfl
  exact ⟨_,k,r,f⟩

theorem decide_todo (h : limite D≤x) (u : 0<M) (g : fiable D M x) : Collatz := by
  obtain ⟨a,p,r,s⟩ := copia h u (by decide : 0<1) 0
  have f := (g a p r).mpr s
  intro z e
  obtain ⟨b,q,t,k⟩ := copia h u e 0
  exact (llega_a_1_iff z).mpr (identicos_trans (identicos_symm k) ((g b q t).mp f))

theorem necesario (u : 0<M) (g : fiable D M x) (n : ¬Collatz) :
    x<6^D*(3^D+2^D) := lt_of_not_ge (fun h=>n (decide_todo h u g))

theorem escapa (h : limite D≤x) (u : 0<M) (A : Datos → Prop)
    (p : A (carta D M x)) (B : ℕ) :
    ∃ y, B<y ∧ A (carta D M y) ∧ Identicos y 1 := by
  obtain ⟨y,g,r,f⟩ := copia h u (by decide : 0<1) B
  exact ⟨y,g,r ▸ p,f⟩

end CodexBCartasEnCadaClase
#print axioms CodexBCartasEnCadaClase.copias
#print axioms CodexBCartasEnCadaClase.copia
#print axioms CodexBCartasEnCadaClase.decide_todo
#print axioms CodexBCartasEnCadaClase.necesario
#print axioms CodexBCartasEnCadaClase.escapa
