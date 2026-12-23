import CodexBAisladoDeLasUves

/- Codex B · Una condición fija dentro de cada padre. En ese
   conjunto de viajeros se conocen de antemano las dos respuestas
   de la red antigua. No hay ni entrada ni salida. -/
namespace CodexBEntradaAislada
open Salidas (iterar T sumar)
open Reinicios (peso)
open CodexBArranque (Padre P)
open CodexBNudoDeV (dentro En)
open CodexBResiduoTrazo (vuelve expresa modulo)
open CodexBAisladoDeLasUves (despejado aislado solo traslada elige)
open CodexBTodosLosPadresEnCadaGrupo (tramo conserva)
open CodexBRedAmpliada (via)
open CodexBPresupuestoDeRodeo (Via abre)
open CodexBColocacionEnDieciocho (reduce dieciocho)
open CodexBVentanaTernaria (largo periodo)
open CodexBPasoTernario (unidad)
open CodexBUmbralDeVentanas (despues)
attribute [local irreducible] iterar T peso QuinceMenos.pendientes
variable {r t a n y z v : ℕ}

def origen (r t y : ℕ) := En r y ∧ y%modulo 16 4=P r t ∧ iterar 16 y%4096=0
def valido (r t : ℕ) := t<9 ∧ despejado 243 (P r t)=true
def alcanza (r t n : ℕ) := ∀ z, z%3≠0 →
    ∃ y, origen r t y ∧ Via (iterar 28 y) z n 2

theorem altura (p : Padre r) (l : t<9) : P r t<modulo 16 4 := by
  have b := (CodexBTachaPadres.padres.2 _ p).2
  unfold P modulo;omega

theorem libre (e : valido r t) (q : origen r t y) : aislado y := by
  apply solo _ q.2.2
  apply traslada e.2
  rw [←q.2.1]
  exact Nat.mod_mod_of_dvd _ (by decide : 81∣modulo 16 4)

theorem peso_fijo (p : Padre r) (t : ℕ) : peso 16 (P r t)=peso 16 r :=
  (expresa (J:=16) (K:=2) (r:=r) (x:=P r t)
    (CodexBTachaPadres.padres.2 _ p).2 (dentro p t).2).1

theorem restituye (p : Padre r) (l : t<9) (q : 0<v)
    (a : 2^12*v ≡ iterar 16 (P r t) [MOD 3^(4+peso 16 r)]) :
    ∃ y, origen r t y ∧ iterar 28 y=v := by
  rw [←peso_fijo p t] at a
  obtain ⟨y,_,e,g,_⟩ := vuelve (altura p l) (Nat.mul_pos (by positivity) q) a
  have c : y%589824=r := by
    rw [←Nat.mod_mod_of_dvd y (by decide : 589824∣modulo 16 4),e,(dentro p t).2]
  refine ⟨y,⟨⟨p,c⟩,e,by rw [g];omega⟩,?_⟩
  rw [show 28=16+12 by decide,sumar,g,CodexBCopiasEnProgresion.quita]

theorem entrega (p : Padre r) (l : t<9)
    (f : ∀ z, z%3≠0 → ∃ v, 2^12*v ≡ iterar 16 (P r t) [MOD 3^(4+peso 16 r)] ∧ Via v z n 2) :
    alcanza r t n := by
  intro z q
  obtain ⟨v,e,u⟩ := f z q
  have b : 0<v := by
    by_contra! h
    obtain ⟨j,_,_,c,_⟩ := u
    have g := (CodexBSinRadioDeEncuentro.acota j v).2
    rw [c,show v=0 by omega,mul_zero] at g
    omega
  obtain ⟨y,g,c⟩ := restituye p l b e
  exact ⟨y,g,by rwa [c]⟩

theorem ajusta {k : ℕ} (p : a%3≠0) (l : 12≤largo k) : ∃ v, v%3≠0 ∧ 2^12*v ≡ a [MOD 3^(k+1)] := by
  refine ⟨_,unidad _ p (largo k-12),?_⟩
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le l]
  simpa only [one_mul] using (periodo k).mul_right a

theorem catorce (p : Padre r) (h : peso 16 r≤14) :
    ∃ t, valido r t ∧ alcanza r t 516560918 := by
  obtain ⟨t,b,f⟩ := elige p
  obtain ⟨a,u,g⟩ := ajusta (despues (via (dentro p t)) (by decide : 0<16)) (by decide : 12≤largo 17)
  refine ⟨t,⟨b,f⟩,entrega p b ?_⟩
  intro z q
  obtain ⟨v,e,c⟩ := dieciocho _ _ u q
  exact ⟨v,((e.mul_left (2^12)).trans g).of_dvd (pow_dvd_pow 3 (by omega)),c⟩

end CodexBEntradaAislada
#print axioms CodexBEntradaAislada.libre
#print axioms CodexBEntradaAislada.restituye
#print axioms CodexBEntradaAislada.catorce
