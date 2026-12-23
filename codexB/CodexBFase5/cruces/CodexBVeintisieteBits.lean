import CodexBUnResiduoPorSalida

/- Codex B · Exactamente 27 bits para saber si se tacha por el
   cruce. Los pesos iguales comparten la misma tabla por traslación. -/
namespace CodexBVeintisieteBits
open Salidas (T iterar)
open Reinicios (peso alzar)
open CodexBArranque (P Padre)
open CodexBNudoDeV (En dentro)
open CodexBUltimoBrazo (V)
open CodexBAjusteEnlace (rectangulo)
open CodexBEncuentroDieciseis (en)
open CodexBDeCualquierPadreACualquiera (Cruce pasa todos)
open CodexBUnResiduoPorSalida (indice traslada)
open CodexBResiduoTrazo (tamano)
set_option maxHeartbeats 12000000
set_option maxRecDepth 52000
set_option Elab.async false

theorem padre : Padre 91 := by unfold Padre;decide +kernel
theorem fuera : ¬Padre 295003 := by unfold Padre;decide +kernel
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s i j t a b d : ℕ}

def tacha (r i : ℕ) := ∃ x, Cruce (P r i) x
def periodo (r d : ℕ) := ∀ i, tacha r i ↔ tacha r (i+d)

theorem conserva (h : Padre r) (p : Padre s) (w : peso 16 r=peso 16 s)
    (e : iterar 16 (P r i) ≡ iterar 16 (P s j) [MOD 2^27]) (g : tacha r i) : tacha s j := by
  obtain ⟨x,u⟩ := g
  obtain ⟨q,b,c⟩ := (CodexBTodasLasSalidas.iff (dentro h i) (en u.menor)).mp u
  obtain ⟨z,l⟩ := traslada p c b w e
  rw [w] at b
  exact ⟨z,pasa l b⟩

theorem cambia (h : Padre r) (p : Padre s) (w : peso 16 r=peso 16 s) :
    ∃ d<2^27, ∀ i, tacha r i ↔ tacha s (i+d) := by
  have t : iterar 16 s<3^(2+peso 16 s) := by
    rw [add_comm,pow_add]
    exact tamano (b:=3^2) (CodexBTachaPadres.padres.2 s p).2
  obtain ⟨d,m,j,_,e⟩ := rectangulo (Nat.Coprime.pow (2+peso 16 s) 27
    (by decide : Nat.Coprime 3 2)) (by positivity) (by positivity) t
    (Nat.mod_lt (iterar 16 r) (by decide))
  refine ⟨d,m,fun i=>?_⟩
  have g : iterar 16 (P r i) ≡ iterar 16 (P s (i+d)) [MOD 2^27] := by
    rw [indice,indice,w,add_comm i d,mul_add,←add_assoc,e]
    exact Nat.ModEq.add_right _ (by rw [Nat.ModEq,Nat.add_mul_mod_self_left,Nat.mod_mod])
  exact ⟨conserva h p w g,conserva p h w.symm g.symm⟩

theorem suficiente (p : Padre r) : periodo r (2^27) := by
  intro i
  have g : iterar 16 (P r i) ≡ iterar 16 (P r (i+2^27)) [MOD 2^27] := by
    rw [indice,indice,mul_add,←add_assoc,Nat.ModEq,Nat.add_mul_mod_self_right]
  exact ⟨conserva p p rfl g,conserva p p rfl g.symm⟩

theorem ultimo (p : Padre r) : ¬periodo r (2^26) := by
  intro f
  obtain ⟨u,_,v,_,z⟩ := todos p padre
  have g : Cruce (P r u) (P 91 v) := by simpa using z 0
  obtain ⟨x,k⟩ := (f u).mp ⟨_,g⟩
  have e := k.vertice
  rw [show P r (u+2^26)=P r u+2^27*(9*2^15) by unfold P;ring,(alzar _ _ _).1,
    g.impares,g.vertice,V,V,P] at e
  have h : x%589824=295003 := by omega
  exact fuera (h ▸ (en k.menor).1 : Padre 295003)

theorem multiplo (p : periodo r a) (h : a∣b) : periodo r b := by
  obtain ⟨k,rfl⟩ := h
  intro t
  induction k with
  | zero => rw [mul_zero,add_zero]
  | succ k ih => rw [Nat.mul_succ,←add_assoc];exact ih.trans (p _)

theorem resto (p : periodo r a) (q : periodo r b) : periodo r (b%a) := by
  intro t
  have f := multiplo p (dvd_mul_right a (b/a)) (t+b%a)
  rw [add_assoc,Nat.mod_add_div] at f
  exact (q t).trans f.symm

theorem comun (p : periodo r a) (q : periodo r b) : periodo r (Nat.gcd a b) := by
  induction a,b using Nat.gcd.induction with
  | H0 n => rwa [Nat.gcd_zero_left]
  | H1 m n _ ih => rw [Nat.gcd_rec];exact ih (resto p q) p

theorem divisor (q : Padre r) (p : periodo r d) (h : d∣2^27) : 2^27=d := by
  obtain ⟨u,f⟩ := h
  by_cases e : u=1
  · rwa [e,mul_one] at f
  obtain ⟨k,g,l⟩ := Nat.exists_prime_and_dvd e
  have b : k∣2^27 := f.symm ▸ dvd_mul_of_dvd_right l d
  have y : d∣2^27/k := by
    rw [Nat.dvd_div_iff_mul_dvd b,mul_comm k,f]
    exact Nat.mul_dvd_mul_left d l
  obtain rfl := (Nat.prime_dvd_prime_iff_eq g Nat.prime_two).mp (g.dvd_of_dvd_pow b)
  exact (ultimo q (multiplo p y)).elim

theorem exacto (q : Padre r) : periodo r d ↔ 2^27∣d := by
  refine ⟨fun h=>?_,multiplo (suficiente q)⟩
  have f := divisor q (comun h (suficiente q)) (Nat.gcd_dvd_right _ _)
  exact f.symm ▸ Nat.gcd_dvd_left d (2^27)

end CodexBVeintisieteBits
#print axioms CodexBVeintisieteBits.cambia
#print axioms CodexBVeintisieteBits.ultimo
#print axioms CodexBVeintisieteBits.exacto
