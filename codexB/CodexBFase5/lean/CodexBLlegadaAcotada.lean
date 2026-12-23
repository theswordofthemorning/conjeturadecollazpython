import CodexBReservaCaja

/- Codex B · Inversión uniforme con techo proporcional.
   La fecha del visitante es libre al entrar en el argumento. -/
namespace CodexBLlegadaAcotada
open Salidas Reinicios CodexBPotencialCaja
variable {a d i j y z c b C K u v : ℕ}

theorem resta (p : 0<a) (e : iterar i y=a+d)
    (m : 3^peso i y * c=d) :
    ∃ z, 0<z ∧ y=z+2^i*c ∧ peso i y=peso i z ∧ iterar i z=a := by
  obtain ⟨z,h,f,g,t⟩ := RelojPar.resta (W:=0) (B:=0) (v:=d) (h:=0) p
    (y:=y) (n:=i) (c:=c) (by simp [RelojPar.banda,e]) (by simpa using m)
  simp only [RelojPar.banda,pow_zero,one_mul] at t
  exact ⟨z,h,f,g,by omega⟩

theorem deshace (p : 0<a) (e : iterar i y=a+d) (t : Dentro b i y)
    (l : 3^K ∣ d) (s : 2*b*a<K*d) :
    ∃ z c, 0<z ∧ 0<c ∧ y=z+2^i*c ∧ peso i y=peso i z ∧
      iterar i z=a ∧ 3^peso i z*c=d ∧ peso i z<K := by
  have w := peso_corto t p e l s
  obtain ⟨c,q⟩ := dvd_trans (pow_dvd_pow 3 w.le) l
  obtain ⟨z,h,f,g,r⟩ := resta p e q.symm
  have u : 0<d := Nat.pos_of_mul_pos_left (by omega : 0<K*d)
  have v : 0<c := Nat.pos_of_mul_pos_left (q ▸ u : 0<3^peso i y*c)
  exact ⟨z,c,h,v,f,g,r,by rw [←g,q],by omega⟩

def tritos (a C : ℕ) := 2*C*a+1
def reloj (a C : ℕ) := C+2*tritos a C

theorem fecha (v : 0<d) (m : y≤C*d) (l : 2^i*c≤y)
    (w : u<K) (r : 3^u*c=d) : i<C+2*K := by
  have t : 2^i≤C*3^u := by
    apply Nat.le_of_mul_le_mul_right _ v
    calc
      _ = 3^u*(2^i*c) := by rw [r.symm];ring
      _ ≤ 3^u*(C*d) := Nat.mul_le_mul_left _ (l.trans m)
      _ = _ := by ring
  have j : 3^u≤2^(2*K) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0<3) w.le).trans
      (Nat.pow_le_pow_left (by decide) _)
  have g : 2^i<2^(C+2*K) := by
    rw [pow_add]
    exact t.trans_lt ((Nat.mul_le_mul_left C j).trans_lt
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self (by decide)) (by positivity)))
  by_contra! h
  exact g.not_ge (Nat.pow_le_pow_right (by decide) h)

theorem corta (p : 0<a) (v : 0<d) (s : b≤C*d) (e : iterar i y=a+d)
    (t : Dentro b i y) (l : 3^tritos a C ∣ d) :
    i<reloj a C ∧ ∃ z c, 0<z ∧ 0<c ∧ y=z+2^i*c ∧
      peso i y=peso i z ∧ iterar i z=a ∧ 3^peso i z*c=d ∧ peso i z<tritos a C := by
  have f : 2*b*a<tritos a C*d := by
    unfold tritos
    linarith only [Nat.mul_le_mul_right (2*a) s,v]
  obtain ⟨z,c,h,u,m,w,q,r,g⟩ := deshace p e t l f
  exact ⟨fecha v (le_trans (show y≤b from t 0 (Nat.zero_le _)) s) (by omega) g r,
    z,c,h,u,m,w,q,r,g⟩

end CodexBLlegadaAcotada

#print axioms CodexBLlegadaAcotada.deshace
#print axioms CodexBLlegadaAcotada.fecha
#print axioms CodexBLlegadaAcotada.corta
