import CodexBCorreccion

/- Codex B · Caracterización sin límite de tamaño del destino.
   Tras fijar los bits iniciales, cada peso positivo da una sola
   pregunta de cobertura modular, independiente del resto prescrito. -/
namespace CodexBCubreReloj
open Salidas Reinicios CodexBTrazo CodexBCorreccion CodexBResiduoTrazo
variable {x y d k r c w i j z a J K : ℕ}

theorem levanta (p : Forma d w c) (v : 0<y)
    (h : 2^d*y ≡ c+3^w*r [MOD 3^(w+k)]) :
    ∃ x, 0<x ∧ x ≡ r [MOD 3^k] ∧ Trazo d w x y := by
  induction p generalizing y with
  | vacia d =>
    rw [zero_add,pow_zero,one_mul,zero_add] at h
    exact ⟨_,by positivity,h,(nulo d).mpr rfl⟩
  | @agrega d i w c l p ih =>
    rw [show w+1+k=w+k+1 by omega,pow_succ' _ (w+k),pow_succ' _ w,mul_assoc,
      add_comm (3*c),add_assoc,←mul_add] at h
    obtain ⟨z,u,t,b⟩ := ultimo v l h
    obtain ⟨x,g,q,f⟩ := ih u t
    have e := junta f b
    rw [Nat.add_sub_of_le l.le] at e
    exact ⟨x,g,q,e⟩

def Cubre (k d w : ℕ) := ∀ a, a%3≠0 →
   ∃ c, Forma d w c ∧ c ≡ a [MOD 3^(w+k)]

theorem todas (v : 0<w) (r : ℕ) : Cubre k d w ↔
    ∀ y, y%3≠0 → ∃ x, 0<x ∧ x ≡ r [MOD 3^k] ∧ Trazo d w x y := by
  constructor
  · intro h y g
    let a := 2^d*y+3^w*(3^k-r%3^k)
    have q : a%3≠0 := by
      have := CodexBPasoTernario.unidad _ g d
      obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w≠0)
      unfold a
      rw [pow_succ',mul_assoc]
      omega
    obtain ⟨c,p,f⟩ := h a q
    apply levanta p (by omega : 0<y)
    symm
    have b : 3^w*r ≡ 3^w*(r%3^k) [MOD 3^(w+k)] := by
      rw [pow_add]
      exact Nat.ModEq.mul_left' _ (show r ≡ r%3^k [MOD 3^k] from (Nat.mod_mod _ _).symm)
    apply (f.add b).trans
    unfold a
    rw [add_assoc,←mul_add,Nat.sub_add_cancel (Nat.mod_lt _ (by positivity)).le,←pow_add]
    exact Nat.add_mod_right _ _
  intro h a q
  have v' : (a+3^w*r)%3≠0 := by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w≠0)
    rw [pow_succ',mul_assoc]
    omega
  have u : (2^d)%3≠0 := by simpa using CodexBPasoTernario.unidad 1 (by decide) d
  obtain ⟨i,m,_,t⟩ := CodexBPasoTernario.ajusta v' u 0 (w+k)
  obtain ⟨x,_,s,z⟩ := h (2^i) (by simpa using CodexBPasoTernario.unidad 1 (by decide) i)
  obtain ⟨c,p,e⟩ := ajusta z
  have f : c+3^w*x ≡ a+3^w*r [MOD 3^(w+k)] := by
    rw [←e,mul_comm (2^d),t]
    exact Nat.add_mul_mod_self_left _ _ _
  have b : 3^w*x ≡ 3^w*r [MOD 3^(w+k)] := by rw [pow_add];exact s.mul_left' _
  exact ⟨c,p,Nat.ModEq.add_right_cancel b f⟩

theorem universal (v : 0<w) (l : r<modulo J K) :
    Todos J K r (J+d) (peso J r+w) ↔ Cubre (K+peso J r) d w := by
  rw [todas v (iterar J r)]
  constructor
  · intro h y g
    obtain ⟨x,q,u,t⟩ := h y g
    obtain ⟨f,a⟩ := expresa l u
    obtain ⟨b,c⟩ := corta t
    rw [f] at c
    rw [show peso d (iterar J x)=w by omega] at b
    exact ⟨_,BasesPadres.positivo J x q,a,b⟩
  intro h y g
  obtain ⟨z,q,u,t⟩ := h y g
  obtain ⟨x,p,f,e⟩ := vuelve l q u
  exact ⟨x,p,f,junta e t⟩

end CodexBCubreReloj

#print axioms CodexBCubreReloj.levanta
#print axioms CodexBCubreReloj.todas
#print axioms CodexBCubreReloj.universal

