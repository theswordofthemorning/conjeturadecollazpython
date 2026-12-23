import CodexBDosSubfamilias17

/- Codex B · Toda tabla fija de residuos falla en una progresión
   entera, aun si sólo se pide decidir una de las dos redes y aun
   si se ignora un tramo inicial arbitrario. -/
namespace CodexBSinTabla17
open CodexBPrueba31483 CodexBDosRectas17 CodexBRedDePlazo
open CodexBRedesEn31483 CodexBEleccionDeRuta CodexBDosSubfamilias17
open CodexBArranque (P)
variable {f D : ℕ → Prop} {q H : ℕ}

def depende (f : ℕ → Prop) (q H : ℕ) :=
  ∀ a b, H≤a → H≤b → a ≡ b [MOD q] → (f a ↔ f b)

def decideRed (D : ℕ → Prop) :=
  (∀ x, primera x → D x) ∧ (∀ x, D x → minimo 17 x)

def error (D f : ℕ → Prop) (H n : ℕ) :=
  H≤2*n ∧ quieto n ∧ ¬(f (2*n) ↔ D (P 31483 (2*n)))

theorem falla (p : decideRed D) (d : 0<q) (e : depende f q H) :
    frecuente (error D f H) := by
  obtain ⟨k,_,r,b,s,h,v,w,g⟩ := dos_series d 0
  have alto {t u : ℕ} (a : 0<t) (i : ℕ) : H≤2*(u+t*(H+i)) := by
    have l := Nat.mul_le_mul_right (H+i) a
    omega
  have a : H≤2*(r+b*(H+0)) := alto v _
  have c : H≤2*(s+h*(H+0)) := alto w _
  by_cases m : f (2*(r+b*(H+0)))
  · refine ⟨s+h*H,h,w,fun i=>?_⟩
    rw [add_assoc,←mul_add]
    have l := g (H+0) (H+i)
    have t := alto (u:=s) w i
    have f0 := (e _ _ a t (indices l).1).mp m
    rw [error,←padre]
    exact ⟨t,l.2.2.1,fun v0=>l.2.2.2.2.2.2.2.2.1 (p.2 _ (v0.mp f0))⟩
  refine ⟨r+b*H,b,v,fun i=>?_⟩
  rw [add_assoc,←mul_add]
  have l := g (H+i) (H+0)
  have t := alto (u:=r) v i
  have s0 := e _ _ t c (indices l).1
  have s1 := e _ _ a c (indices (g (H+0) (H+0))).1
  rw [error,←padre]
  exact ⟨t,l.2.1,fun v0=>m (s1.mpr (s0.mp (v0.mpr (p.1 _ l.2.2.2.2.2.1))))⟩

theorem imposible (p : decideRed D) (d : 0<q) (H : ℕ) :
    ¬depende (fun t=>D (P 31483 t)) q H := by
  intro h
  obtain ⟨_,_,_,g⟩ := falla p d h
  exact (g 0).2.2 Iff.rfl

theorem ventana (d : 0<q) (H : ℕ) :
    ¬depende (fun t=>minimo 17 (P 31483 t)) q H :=
  imposible ⟨fun _=>menor,fun _=>id⟩ d H

theorem combinada (d : 0<q) (H : ℕ) :
    ¬depende (fun t=>primera (P 31483 t)) q H :=
  imposible ⟨fun _=>id,fun _=>menor⟩ d H

end CodexBSinTabla17
#print axioms CodexBSinTabla17.falla
#print axioms CodexBSinTabla17.ventana
#print axioms CodexBSinTabla17.combinada
