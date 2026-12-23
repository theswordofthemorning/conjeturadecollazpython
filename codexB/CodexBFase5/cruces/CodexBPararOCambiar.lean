import CodexBEleccionDeRuta

/- Codex B · Dos salidas tras un tramo común. La segunda permite
   descartar incluso frente a un factor prescrito de antemano. -/
namespace CodexBPararOCambiar
open CodexBPrueba31483 CodexBDosRectas17 CodexBRedDePlazo
open CodexBSegmento31483 CodexBEleccionDeRuta
variable {k n m u z : ℕ}

def desciende (k n : ℕ) := ∃ m, grupo 17 (B n) (B m) ∧ 5^k*B m≤3^k*B n
def seDetiene (k n : ℕ) := ∃ m, tramo k n m ∧ m ≡ 0 [MOD 131072]
def cambiaPadre (k n : ℕ) :=
  ∃ t, tramo k n (22106+131072*t) ∧ desciende (3*(k+1)) (29876+177147*t)

theorem bajadas (k : ℕ) : disponible (desciende k) := by
  induction k with
  | zero => exact ⟨0,0,fun n _=>⟨n,.refl _,le_rfl⟩⟩
  | succ k ih =>
    apply entrada (d:=12) (u:=645) (a:=2187) (v:=344) ih (by decide) (by decide) (by decide)
    rintro t ⟨m,q,r⟩
    refine ⟨m,.trans _ _ _ (.rel _ _ (baja t)) q,?_⟩
    calc
      _ = 5*(5^k*B m) := by rw [pow_succ',mul_assoc]
      _ ≤ 5*(3^k*B (344+2187*t)) := Nat.mul_le_mul_left _ r
      _ = 3^k*(5*B (344+2187*t)) := by ac_rfl
      _ ≤ 3^k*(3*B (645+4096*t)) := Nat.mul_le_mul_left _ (bajo t).le
      _ = _ := by rw [pow_succ 3,mul_assoc,show (2:ℕ)^12=4096 by decide]

theorem subidas (k : ℕ) {P : ℕ → Prop} (p : disponible P) :
    disponible (fun n=>∃ m, tramo k n m ∧ P m) := by
  induction k with
  | zero =>
    obtain ⟨i,c,q⟩ := p
    exact ⟨i,c,fun n h=>⟨n,.cero _,q n h⟩⟩
  | succ k ih =>
    apply entrada (d:=17) (u:=39158) (a:=177147) (v:=52923) ih (by decide) (by decide) (by decide)
    rintro t ⟨m,h,f⟩
    exact ⟨m,.mas t h,f⟩

theorem parada (k : ℕ) : disponible (seDetiene k) :=
  subidas k (P:=fun m=>m ≡ 0 [MOD 131072]) ⟨17,0,fun _ p=>p⟩

theorem cambio (k : ℕ) : disponible (cambiaPadre k) := by
  have v : disponible (fun m=>∃ t, m=22106+131072*t ∧
      desciende (3*(k+1)) (29876+177147*t)) := by
    apply entrada (d:=17) (u:=22106) (a:=177147) (v:=29876) (bajadas _)
      (by decide) (by decide) (by decide)
    exact fun t h=>⟨t,rfl,h⟩
  obtain ⟨i,c,p⟩ := subidas k v
  refine ⟨i,c,fun n h=>?_⟩
  obtain ⟨_,g,t,rfl,r⟩ := p n h
  exact ⟨t,g,r⟩

theorem cruza (t : ℕ) (q : tramo k n (22106+131072*t)) :
    grupo 17 (A n) (B (29876+177147*t)) ∧
    2^(k+1)*B (29876+177147*t)<3^(k+1)*A n := by
  obtain ⟨g,h⟩ := precio q
  have v := (alto (22106+131072*t)).2
  rw [AB] at v
  refine ⟨.trans _ _ _ g (.rel _ _ (cambia t)),?_⟩
  calc
    _ = 2^k*(2*B (29876+177147*t)) := by rw [pow_succ,mul_assoc]
    _ < 2^k*(3*A (22106+131072*t)) := Nat.mul_lt_mul_of_pos_left v (by positivity)
    _ = 3*(2^k*A (22106+131072*t)) := by ac_rfl
    _ ≤ 3*(3^k*A n) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [pow_succ',mul_assoc]

theorem factor (p : cambiaPadre k n) :
    ∃ m, grupo 17 (A n) (B m) ∧ 2^(k+1)*B m<A n := by
  obtain ⟨t,h,m,q,f⟩ := p
  obtain ⟨a,c⟩ := cruza t h
  refine ⟨m,.trans _ _ _ a q,?_⟩
  set e := k+1
  suffices 5^(3*e)*(2^e*B m)<5^(3*e)*A n from Nat.lt_of_mul_lt_mul_left this
  calc
    _ = 2^e*(5^(3*e)*B m) := by ac_rfl
    _ ≤ 2^e*(3^(3*e)*B (29876+177147*t)) := Nat.mul_le_mul_left _ f
    _ = 3^(3*e)*(2^e*B (29876+177147*t)) := by ac_rfl
    _ < 3^(3*e)*(3^e*A n) := Nat.mul_lt_mul_of_pos_left c (by positivity)
    _ = (3^4)^e*A n := by rw [←mul_assoc,←pow_add,←pow_mul,show 3*e+e=4*e by omega]
    _ ≤ (5^3)^e*A n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) e)
    _ = _ := by rw [pow_mul]

end CodexBPararOCambiar
#print axioms CodexBPararOCambiar.parada
#print axioms CodexBPararOCambiar.cambio
#print axioms CodexBPararOCambiar.factor
