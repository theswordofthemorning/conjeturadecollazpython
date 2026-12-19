import SaltosCapas

/-!
  En el conjunto 0≤a≤D, 0≤b<L·3^a, la imagen de cualquier hijo par
  queda en el conjunto. Sólo los impares del último nivel pueden salir.
  El nuevo desplazamiento es entonces exactamente 3j+2.
-/
namespace CapasAltas
open Finset Filter Topology CollatzLocal CollatzLocal.Descent CollatzLocal.Narrow.TailDensity
open Auditoria Auditoria.Arbol Fuse Fuse.Linear TresPistas
open scoped Classical
noncomputable section
variable {m u h k n a b j D x : ℕ} {F : ℕ → Prop} {p q : Pt} {s : SetP} {δ : ℝ}
local notation "ℓ" => Ritmo.rango
variable {L : ℕ}

def Dentro (D L : ℕ) (p : Pt) := p.1 ≤ D ∧ p.2 < L*3^p.1

def sale (D L : ℕ) (j : ℕ) :=
  j < L*3^D ∧ 2*j+1 < L*3^D+3^D

def punta (D j : ℕ) : Pt := (D+1,3*j+2)

theorem en_cero (hl : 0<L) (D : ℕ) : Dentro D L (0,0) :=
  ⟨Nat.zero_le _,by simpa using hl⟩

theorem controla (hn : D≤n) (hl : L*3^D ≤ 2^n) (hp : Dentro D L p) :
    p ∈ Listas.abanico n := by
  obtain ⟨ha,hb⟩ := hp
  exact Listas.miembro.mpr ⟨ha.trans hn,hb.trans_le ((Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) ha)).trans hl)⟩

theorem afuera (hj : sale D L j) : Dentro (D+1) L (punta D j) := by
  refine ⟨le_rfl,?_⟩
  change 3*j+2 < L*3^(D+1)
  rw [pow_succ,←mul_assoc]
  have := hj.1
  omega

theorem imagen (hp : Dentro D L p) (hb : b<2) :
    Dentro D L (adv b p) ∨ ∃ j, sale D L j ∧ adv b p = punta D j := by
  obtain ⟨ha,hl⟩ := hp
  have hu : lift p b < L*3^p.1+3^p.1 := by
    unfold lift
    exact Nat.add_lt_add_of_lt_of_le hl (by interval_cases b <;> simp)
  have he : lift p b < 2*(L*3^p.1) := by
    have hh : 0<L := Nat.pos_of_ne_zero (by intro h; simp [h] at hl)
    have := Nat.le_mul_of_pos_left (3^p.1) hh
    omega
  have hd := adv_state p b
  rcases Nat.mod_two_eq_zero_or_one (lift p b) with h|h
  · rw [h,pow_zero,one_mul] at hd
    left
    rw [Dentro,adv_level,h,add_zero]
    exact ⟨ha,by omega⟩
  rw [h,pow_one] at hd
  have ho : (adv b p).1=p.1+1 := by rw [adv_level,h]
  rcases Nat.eq_or_lt_of_le ha with e|e
  · right
    refine ⟨lift p b/2,?_,Prod.ext (by rw [ho,e];rfl) ?_⟩
    · rw [←e]
      exact ⟨by omega,by omega⟩
    change _ = 3*(lift p b/2)+2
    omega
  left
  rw [Dentro,ho,pow_succ,←mul_assoc]
  exact ⟨e,by omega⟩

theorem pasa (p : Pt) (hb : b<2) (u : ℕ) :
    CollatzPosDens.Level.FixedTime.tmap (lift p (b+2*u)) = lift (adv b p) u := by
  have h := (Parejas.leer (k:=1) u (by simpa using hb : b<2^1) p).1
  change Salidas.T (lift p (b+2*u)) = _
  simpa only [pow_one,Salidas.iterar,walk,Nat.mod_eq_of_lt hb] using h

theorem ultima (hf : After m F) (hu : m≤u) (hb : b<2)
    (h : ∀ p, Dentro D L p → F (lift p u))
    (hn : ¬∀ p, Dentro D L p → F (lift p (b+2*u))) :
    ∃ j, sale D L j ∧ ¬F (lift (punta D j) u) := by
  push Not at hn
  obtain ⟨p,hp,hn⟩ := hn
  have hc : ¬F (lift (adv b p) u) := by
    rw [←pasa _ hb,hf _ ((by omega : m≤b+2*u).trans (Franja.alza p _))]
    exact hn
  rcases imagen hp hb with hi|⟨j,hj,he⟩
  · exact (hc (h _ hi)).elim
  exact ⟨j,hj,he ▸ hc⟩

end
#print axioms controla
#print axioms afuera
#print axioms imagen
#print axioms pasa
#print axioms ultima
end CapasAltas
