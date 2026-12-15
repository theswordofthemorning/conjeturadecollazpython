/- Tritonas. Certificado de un patrón directo, sin hipótesis sobre
   los intercambios que pueda admitir su prefijo. -/
import DirectasPeso
namespace Tritonas.Pesos
open TresMarcas.Ultimo TresMarcas.Ultimo.Potencias Salidas Reinicios

def validaDirecta (f : Fila) : Bool :=
  let b := iterar f.L f.z
  decide (0<f.z ∧ 3 ∣ f.z+1 ∧ 1≤f.t ∧ f.t≤f.L ∧ f.L≤f.j ∧ f.j≤2*f.k+1 ∧
    f.h+f.d≤2*f.k ∧ f.j-f.L<2^64 ∧
    residuoEn (3^(f.g+1)) 64 (f.j-f.L)=b ∧ peso f.L f.z=f.g ∧
    iterar f.t (3*f.z+2)=f.w+2^(f.L-f.t)*b ∧ peso f.t (3*f.z+2)+1=f.g ∧
    iterar (f.t-1) (3*f.z+2)%2=1 ∧ iterar f.h f.w=1 ∧ 2*peso f.h f.w=f.h+f.d+2)

theorem baseDirecta {f : Fila} (vf : validaDirecta f=true) :
    ∃ z, Directo f.k z f.j f.g f.d := by
  simp only [validaDirecta,decide_eq_true_eq] at vf
  obtain ⟨hz,dz,ht,tl,lj,jk,hd,l,r,p,e,q,u,c,h⟩ := vf
  obtain ⟨a,b⟩ := residuo l r
  let z := f.z+2^f.L*(3*a)
  have iz := alzar f.L f.z (3*a)
  rw [p,←b] at iz
  have tr : 3*z+2=3*f.z+2+2^f.L*(3*(3*a)) := by unfold z; grind
  have de := alzar f.t (3*f.z+2) (2^(f.L-f.t)*(3*(3*a)))
  have b' : f.w+2^(f.L-f.t)*iterar f.L f.z+
      3^(peso f.t (3*f.z+2))*(2^(f.L-f.t)*(3*(3*a)))=f.w+2^(2*f.k-f.d) := by
    rw [Nat.mul_left_comm (3^_),←Nat.mul_assoc (3^_),←Nat.pow_succ,Nat.succ_eq_add_one,q,
      Nat.add_assoc,←Nat.mul_add,←b,←Nat.pow_add,
      show f.L-f.t+(f.j-f.L)=2*f.k-f.d by unfold Fila.j at *; omega]
  rw [e,b',←Nat.mul_assoc (2^f.t),←Nat.pow_add,Nat.add_sub_of_le tl,←tr] at de
  have salida : iterar f.j z=1 := by
    unfold z
    rw [←Nat.add_sub_of_le lj,sumar,iz.1,potencia]
  have cuenta : peso f.j z=f.g := by
    unfold z
    rw [←Nat.add_sub_of_le lj,sumaPeso,iz.1,iz.2,puro,Nat.add_zero]
  have menor := Vigentes.pendiente f.j z
  rw [salida,cuenta,Nat.mul_one] at menor
  have bajo := Nat.mul_le_mul_right z
    (Nat.pow_le_pow_right (by decide : 0<3) (show 1≤f.g by omega))
  have pos : 0<z := by unfold z; omega
  have col := cola hd c h
  have m := alzar (2*f.k-f.d) f.w 1
  rw [Nat.mul_one,Nat.mul_one,col.1,col.2] at m
  have pc : Proporcional f.k z f.j f.g := by
    refine ⟨pos,?_,?_,Or.inl ⟨salida,?_,cuenta,?_⟩⟩
    · unfold z; rw [Nat.mul_left_comm]; omega
    · by_cases w : f.j=2*f.k+1
      · right; rw [w] at menor; omega
      left; omega
    · rw [show f.j=f.t+(2*f.k-f.d) by unfold Fila.j; omega,sumar,de.1,m.1]
    rw [show f.j=f.t+(2*f.k-f.d) by unfold Fila.j; omega,sumaPeso,de.1,de.2,m.2]
    omega
  refine ⟨z,⟨pc,Or.inl ⟨salida,f.t-1,by omega,by unfold Fila.j; omega,?_,?_⟩⟩,salida⟩
  · have s : 2^f.L*(3*(3*a))=2^(f.t-1)*(2*(2^(f.L-f.t)*(3*(3*a)))) := by
      rw [←Nat.mul_assoc (2^(f.t-1)),←Nat.pow_succ,Nat.succ_eq_add_one,show f.t-1+1=f.t by omega,
        ←Nat.mul_assoc (2^f.t),←Nat.pow_add,Nat.add_sub_of_le tl]
    rw [tr,s,(alzar (f.t-1) _ _).1,←Nat.mul_assoc (3^_),Nat.mul_comm (3^_) 2,Nat.mul_assoc]
    omega
  rw [show f.t-1+1=f.t by omega,de.2,q]

theorem serieDirecta {f : Fila} (v : validaDirecta f=true) (n : Nat) :
    ∃ z, Directo (f.k+3^f.g*n) z (f.j+2*(3^f.g*n)) f.g f.d := by
  obtain ⟨z,p,u⟩ := baseDirecta v
  obtain ⟨a,e⟩ := periodo f.g n
  refine ⟨_,propaga p e,?_⟩
  have pos := Nat.pow_pos (by decide : 0<3) (n:=f.k+1)
  have g : peso f.j z+0=f.g := by
    rcases p.1.2.2.2 with h|h <;> omega
  simpa using (alza e u g).1

#print axioms baseDirecta
#print axioms serieDirecta
end Tritonas.Pesos
