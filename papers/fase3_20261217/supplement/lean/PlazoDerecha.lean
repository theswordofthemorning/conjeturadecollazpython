/- Todos los plazos posibles cuando y comienza por i impares.
   El mínimo se toma sobre k múltiplo positivo de 3^r. -/
import RachaDerecha

namespace RachaDerecha
open Salidas TresUnos EntradaDirecta

def Contacto (r i j : Nat) := ∃ t k v A, k=3^r*t ∧ 0<k ∧ 81*k+21=2^i*v ∧
    Sitio k A ∧ iterar j A=iterar i (81*k+20)

theorem antes {A y i j v : Nat} (z : y+1=2^i*v) (u : A<y) (e : iterar j A=iterar i y) :
    i<j := by
  by_cases p : i<j
  · exact p
  obtain ⟨d,r⟩ := Nat.exists_eq_add_of_le (show j≤i by omega)
  have f := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) d) (cota j A)
  rw [e,← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add,Nat.add_comm d j,← r,
    Triangulo.racha _ _ _ z,Nat.mul_left_comm,← z] at f
  have := Nat.le_of_mul_le_mul_left f (Nat.pow_pos (by decide))
  omega

theorem cotaContacto {r i j : Nat} (h : 2≤r) (e : Contacto r i j) :
    i<j ∧ 52*3^(r+4)≤21*2^(j-i) := by
  obtain ⟨t,k,v,A,p,g,z,a,f⟩ := e
  have l : A<81*k+20 := by rcases a with ⟨l,b,c⟩|⟨l,b,c⟩ <;> omega
  have b := antes (y:=81*k+20) z l f
  obtain ⟨n,D,u,w,q⟩ := necesario (d:=j-i) h p g z a (by rwa [show j-i+i=j by omega])
  have z1 := piso h w
  have g1 : 0<n := by
    cases n with
    | zero => rw [u] at q; simp only [Nat.zero_add] at q; omega
    | succ => omega
  have y := Nat.pow_le_pow_right (by decide : 0<2) (show D+1≤j-i by omega)
  rw [Nat.pow_succ] at y
  exact ⟨b,by omega⟩

theorem once {r i j : Nat} (h : 2≤r) (e : Contacto r i j) : i+11≤j := by
  obtain ⟨g,y⟩ := cotaContacto h e
  have a := Nat.pow_le_pow_right (by decide : 0<3) (show 6≤r+4 by omega)
  by_cases l : j-i≤10
  · have := Nat.pow_le_pow_right (by decide : 0<2) l; omega
  · omega

theorem testigos : Contacto 2 0 11 ∧ Contacto 14 1 37 := by
  refine ⟨⟨166,1494,121035,113339,rfl,by decide,rfl,Or.inr ⟨1399,by decide,rfl⟩,?_⟩,
          ⟨34126483815/3^14,34126483815,(81*34126483815+21)/2,81*24910504827+20,
           by decide,by decide,by decide,Or.inr ⟨24910504827,by decide,rfl⟩,?_⟩⟩
  · decide +kernel
  · decide +kernel

theorem elegir {r i n D b : Nat} (h : 2^(n+D)<3^(n+r+4)) :
    ∃ t v l u, l<3^r*t ∧ 81*(3^r*t)+21=2^i*v ∧
      27*l+7=2^n*u ∧ 3^(n+1)*u=b+1+2^D*t := by
  obtain ⟨a,c,_,z⟩ := CosteAcceso.levantar i (3^(r+4)) 21 (by rw [Nat.pow_mod]; simp)
  obtain ⟨u,l,y,g,p,q⟩ := EntradaDirecta.elegir n (D+i) (b+2^D*a) (27*(3^r*(b+1)))
  let t := a+2^i*y
  have s : 3^(n+1)*u=b+1+2^D*t := by
    unfold t
    rw [Nat.pow_add 2 D,Nat.mul_assoc (2^D)] at q
    rw [Nat.mul_add]; omega
  refine ⟨t,c+3^(r+4)*y,l,u,grande h p s g,?_,p,s⟩
  rw [show 81*(3^r*t)=3^(r+4)*t by rw [Nat.add_comm r,Nat.pow_add, Nat.mul_assoc]]
  unfold t
  rw [Nat.mul_add,Nat.mul_left_comm (3^(r+4)) (2^i), Nat.mul_add (2^i)]
  omega

theorem suficiente {r i n D : Nat} (h : 2^(n+D)<3^(n+r+4)) (f : Resto r i D) :
    ∃ t v l, l<3^r*t ∧ 81*(3^r*t)+21=2^i*v ∧
      iterar (n+D+i) (81*l+20)=iterar i (81*(3^r*t)+20) := by
  obtain ⟨w,m,C,b,⟨_,z⟩,s,_,u,a⟩ := f
  obtain ⟨t,v,l,y,p,g,j,q⟩ := elegir (i:=i) (b:=b) h
  refine ⟨t,v,l,p,g,?_⟩
  have e : 81*l+20+1=2^n*(3*y) := by rw [Nat.mul_left_comm]; omega
  have d := Triangulo.racha _ _ _ e
  rw [← Nat.mul_assoc,← Nat.pow_succ,q] at d
  have tramo : iterar (n+D) (81*l+20)=C+3^(w+r+4)*t := by
    rw [sumar,show iterar n (81*l+20)=b+2^D*t by omega,trasladar,u,a]
  rw [sumar (n+D),tramo]
  have e1 : C+3^(w+r+4)*t+m=3^w*(2^i*v) := by
    rw [← g,Nat.mul_add,Nat.mul_comm (3^w) 21,Nat.add_comm (_+_) 4,Nat.pow_add 3 4,
        Nat.pow_add 3 w,Nat.mul_assoc (3^4),Nat.mul_assoc (3^w),Nat.mul_left_comm (3^4),show (3:Nat)^4=81 from rfl]
    omega
  have e2 := z v _ (by by_cases h0 : v=0
                       · rw [h0,Nat.mul_zero] at g; omega
                       · omega) e1
  exact Nat.add_right_cancel (e2.trans (Triangulo.racha i _ v g).symm)

theorem exacto {r i j : Nat} (h : 2≤r) :
    Contacto r i j ↔ ∃ n D, j=n+D+i ∧ Resto r i D ∧ 2^(n+D)<3^(n+r+4) := by
  constructor
  · intro e
    have b := (cotaContacto h e).1
    obtain ⟨t,k,v,A,p,g,z,a,f⟩ := e
    obtain ⟨n,D,u,w,q⟩ := necesario (d:=j-i) h p g z a (by rwa [show j-i+i=j by omega])
    exact ⟨n,D,by omega,w,by rw [← u]; exact q⟩
  · rintro ⟨n,D,rfl,w,q⟩
    obtain ⟨t,v,l,p,g,f⟩ := suficiente q w
    exact ⟨t,_,v,_,rfl,by omega,g,Or.inr ⟨l,p,rfl⟩,f⟩

theorem bordes : Contacto 1 0 4 ∧ Contacto 1 0 6 := by
  exact ⟨⟨4,12,993,587,rfl,by decide,rfl,Or.inr ⟨7,by decide,rfl⟩,rfl⟩,
         ⟨11,33,2694,2126,rfl,by decide,rfl,Or.inr ⟨26,by decide,rfl⟩,rfl⟩⟩

#print axioms antes
#print axioms cotaContacto
#print axioms once
#print axioms testigos
#print axioms elegir
#print axioms suficiente
#print axioms exacto
#print axioms bordes
end RachaDerecha
