import CodexBTreintaYSietePorBit

/- Codex B · R303. Con un mismo dibujo de k cifras se puede
   desplazar cada extremo por su módulo propio. El menor
   de los dos tiempos controla las diferencias realizables. -/
namespace CodexBDiferenciaDeDosLecturas
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (tiempo)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y x' y' k : ℕ} {d : ℤ}
set_option maxHeartbeats 1500000

def Ocurre (k : ℕ) (d : ℤ) := ∃ x y : ℕ, Sitio x ∧ Sitio y ∧ Igual x y k ∧ (y:ℤ)-x=d

theorem simetria (h : Igual x y k) : Igual y x k := fun _ a=>(h _ a).symm

theorem opuesta (h : Ocurre k d) : Ocurre k (-d) := by
  obtain ⟨a,b,p,q,t,rfl⟩ := h
  exact ⟨b,a,q,p,simetria t,by omega⟩

theorem copia (p : Sitio x) (e : x ≡ x' [MOD 9*2^tiempo x k]) :
    Sitio x' ∧ Igual x x' k := by
  have q : Sitio x' := by rw [Sitio,←show x%9=x'%9 from e.of_mul_right _];exact p
  exact ⟨q,((codigo p q).mp e).1⟩

theorem traslada (p : Sitio x) (q : Sitio y) (h : Igual x y k)
    (t : tiempo y k ≤ tiempo x k)
    (a : (9:ℤ)*2^tiempo y k ∣ d-((y:ℤ)-x)) : Ocurre k d := by
  let m := 9*2^tiempo x k
  let u := x+m*d.natAbs
  have f : x ≡ u [MOD m] := Eq.symm (Nat.add_mul_mod_self_left _ _ _)
  have e : x ≡ u [MOD 9*2^tiempo y k] :=
    f.of_dvd (Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 t))
  have b : 0 ≤ (u:ℤ)+d := by
    have r : d.natAbs≤m*d.natAbs := Nat.le_mul_of_pos_left _ (by unfold m;positivity)
    unfold u;omega
  let v := ((u:ℤ)+d).toNat
  have g : (v:ℤ)=(u:ℤ)+d := Int.toNat_of_nonneg b
  have w : y ≡ v [MOD 9*2^tiempo y k] := by
    rw [Nat.modEq_iff_dvd,g,show (u:ℤ)+d-y=(u-x)+(d-((y:ℤ)-x)) by ring]
    exact dvd_add (Nat.modEq_iff_dvd.mp e) (by push_cast;exact a)
  obtain ⟨l,z⟩ := copia (k:=k) p f
  obtain ⟨r,s⟩ := copia (k:=k) q w
  exact ⟨u,v,l,r,fun i c=>(z i c).symm.trans ((h i c).trans (s i c)),by omega⟩

end CodexBDiferenciaDeDosLecturas
#print axioms CodexBDiferenciaDeDosLecturas.opuesta
#print axioms CodexBDiferenciaDeDosLecturas.copia
#print axioms CodexBDiferenciaDeDosLecturas.traslada
