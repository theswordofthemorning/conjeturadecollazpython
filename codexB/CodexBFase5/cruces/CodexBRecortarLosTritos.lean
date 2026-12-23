import CodexBTablaDelResto

/- Codex B · El test de q estados se estabiliza al alcanzar un
   trito más que la valuación de φ(q). La reducción es exacta. -/
namespace CodexBRecortarLosTritos
open CodexBEstadosDelResto (estados)
open CodexBSumasDeImpares (Forma)
open CodexBVentanaTernaria (largo recorta)
open CodexBPesoNecesario (Estable)
open CodexBSemillaDeProgresion (B)
variable {h k q r d i j s K : ℕ}
set_option maxHeartbeats 1600000

theorem comun (c : Nat.Coprime 3 s) (u : h≤k) :
    (largo k).gcd (3^h*s)∣largo h := by
  let g := (largo k).gcd (3^h*s)
  have a : g∣largo h*3^(k-h) := by
    rw [show largo h*3^(k-h)=largo k by
      unfold largo;rw [mul_assoc,←pow_add,Nat.add_sub_of_le u]]
    exact Nat.gcd_dvd_left _ _
  have b : g∣largo h*s := by
    unfold largo;rw [mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2
  have v := Nat.dvd_gcd a b
  rwa [Nat.gcd_mul_left,(c.pow_left _).gcd_eq_one,mul_one] at v

theorem compatibilidad (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 s)
    (e : q.totient=3^h*s) (u : h≤k) (g : 2^i ≡ 2^j [MOD 3^(h+1)]) :
    ∃ m, 2^m ≡ 2^i [MOD 3^(k+1)] ∧ 2^m ≡ 2^j [MOD q] := by
  have a := (recorta i h).trans g
  have v : i ≡ j [MOD largo h] :=
    CodexBCicloTernario.posicion a (Nat.mod_lt _ (by unfold largo;positivity))
  have t : (largo k).gcd q.totient∣largo h := by rw [e];exact comun c u
  obtain ⟨m,f,l⟩ := Nat.chineseRemainder' (v.of_dvd t)
  refine ⟨m,(recorta m k).symm.trans ?_,(CodexBOrdenarImpares.vuelta o m).symm.trans ?_⟩
  · rw [show m%largo k = i%largo k from f];exact recorta _ _
  rw [show m%q.totient=j%q.totient from l];exact CodexBOrdenarImpares.vuelta o j

theorem estable (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 s)
    (e : q.totient=3^h*s) (u : h≤k) (l : 0<r) :
    estados k q r=estados h q r := by
  apply Set.Subset.antisymm
  · rintro _ ⟨A,p,f,rfl⟩
    exact ⟨A,p,f.of_dvd (Nat.pow_dvd_pow 3 (Nat.succ_le_succ u)),rfl⟩
  rintro _ ⟨A,p,f,rfl⟩
  cases r with
  | zero => omega
  | succ r =>
    cases p with
    | @paso _ a t j =>
      obtain ⟨i,_,v⟩ := CodexBDosPrefijosDeImpares.busca (by decide : 1%3≠0)
        (dvd_mul_right 3 a) k
      have g : 2^i ≡ 2^j [MOD 3^(h+1)] := Nat.ModEq.add_left_cancel' (3*a)
        ((v.of_dvd (Nat.pow_dvd_pow 3 (Nat.succ_le_succ u))).trans f.symm)
      obtain ⟨m,w,z⟩ := compatibilidad o c e u g
      exact ⟨_,Forma.paso t m,(w.add_left _).trans v,z.add_left _⟩

theorem corta (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 s)
    (e : q.totient=3^h*s) (k : ℕ) (l : 0<r) :
    estados k q r=estados (min k h) q r := by
  rcases le_total k h with t|t
  · rw [min_eq_left t]
  rw [min_eq_right t]
  exact estable o c e t l

theorem decide_peso (v : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (a : Nat.Coprime 3 s) (e : q.totient=3^h*s) (l : 0<K) (d H : ℕ) :
    Estable (B d H q) K ↔ d<K ∧ estados (min (K+H-1) h) q (K-d)=Set.Iio q := by
  rw [CodexBTablaDelResto.exacta v o c l]
  by_cases t : d<K
  · rw [corta o a e _ (by omega : 0<K-d)]
  simp [t]

end CodexBRecortarLosTritos
#print axioms CodexBRecortarLosTritos.comun
#print axioms CodexBRecortarLosTritos.compatibilidad
#print axioms CodexBRecortarLosTritos.estable
#print axioms CodexBRecortarLosTritos.corta
#print axioms CodexBRecortarLosTritos.decide_peso
