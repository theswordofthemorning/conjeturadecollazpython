import FrentePositivo

/- Codex B · Salidas de una racha y las tres filas de F4-258.
   En T, el reloj no se detiene al llegar a uno. Las palabras se leen
   en orden temporal, cero para un sitio par y uno para un sitio impar. -/
namespace CodexBSalidas
open Salidas Reinicios PrecioLibre UnSigno FinDeRacha

theorem agrega (k y : Nat) :
    iterar (k+1) y = T (iterar k y) ∧
    peso (k+1) y = peso k y + iterar k y%2 := by
  rw [sumar, IntervaloVisita.suma]
  simp [iterar,peso]

theorem potencias (n : Nat) : 2^n ≤ 3^n ∧ (2^n = 3^n → n=0) := by
  cases n with
  | zero => simp
  | succ n =>
    have h:=Nat.pow_le_pow_left (by decide : 2≤3) n
    have p:=Nat.pow_pos (n:=n) (by decide : 0<2)
    rw [Nat.pow_succ, Nat.pow_succ]
    omega

/-- El error en coordenadas Y+1 es máximo sólo con uno o dos pasos pares. -/
theorem error (k y : Nat) :
    ∃ e, 2^(k+1)*(iterar (k+1) y+1)=3^peso (k+1) y*(y+1)+e ∧
      e≤3^k ∧ (e=3^k → peso (k+1) y=k ∨ peso (k+1) y+1=k) := by
  induction k with
  | zero =>
    rcases Nat.mod_two_eq_zero_or_one y with b|b
    · refine ⟨1,?_,by decide,?_⟩
      · simp [peso,iterar,T,b]; omega
      · simp [peso,b]
    refine ⟨0,?_,by decide,by simp⟩
    simp [peso,iterar,T,b]; omega
  | succ k ih =>
    obtain ⟨e,f,l,t⟩:=ih
    obtain ⟨a,b⟩:=agrega (k+1) y
    rw [a,b,Nat.pow_succ 2,Nat.mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one (iterar (k+1) y) with r|r
    · have c : 2*(T (iterar (k+1) y)+1)=(iterar (k+1) y+1)+1 := by
        unfold T
        split <;> omega
      rw [r, Nat.add_zero (peso (k+1) y),c,Nat.mul_add,Nat.mul_one,f,Nat.pow_succ 3,Nat.pow_succ 2]
      obtain ⟨u,v⟩:=potencias k
      refine ⟨e+2^k*2,by omega,by omega,fun h => ?_⟩
      have :=v (by omega)
      have :=t (by omega)
      omega
    have c : 2*(T (iterar (k+1) y)+1)=3*(iterar (k+1) y+1) := by
      unfold T
      split <;> omega
    rw [r,c,Nat.mul_left_comm (2^(k+1)) 3,f,@Nat.pow_succ' 3 (peso (k+1) y),
        Nat.mul_assoc 3,Nat.pow_succ 3]
    refine ⟨3*e,by omega,by omega,fun h => ?_⟩
    have :=t (by omega)
    omega

/- Si se pidiera un impar adicional, el término 3^c a la derecha
   impediría la divisibilidad, salvo en el caso de error máximo. -/
theorem alinea {v c Y e Q : Nat} (l : e≤3^c) (m : e=3^c → v≤c)
    (a : 3^v*(Y+1)+e=3^c*(3*Q+1)) : v≤c := by
  apply Nat.le_of_not_gt
  intro h
  have p : 0<3^c := Nat.pow_pos (by decide)
  obtain ⟨b,r⟩:=Nat.exists_eq_add_of_le (by omega : c+1≤v)
  let Z:=3^b*(Y+1)
  have f : 3^c*(3*Z)+e=3^c*(3*Q+1) := by
    unfold Z
    rw [r,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc] at a
    exact a
  have g : 3*Z≤3*Q+1 := Nat.le_of_mul_le_mul_left (by omega) p
  have t:=Nat.mul_le_mul_left (3^c) (by omega : 3*Z+1≤3*Q+1)
  rw [Nat.mul_add,Nat.mul_one] at t
  exact Nat.not_lt_of_ge (m (by omega)) h

/-- Se descarta todo exceso estricto mediante el lema de Astra.
    Los parámetros j,w son la fecha de arranque más dos y el peso más uno. -/
theorem recoge {j w n s u x v c a q Y e : Nat}
    (alto : 2^j≤3^w) (hu : u≤16) (pares : j+9≤w+s)
    (largo : 2^(n+s)≤3^n) (pos : 0<n) (vc : v≤c)
    (l : e≤3^c)
    (f : 3^v*(Y+1)+e=3^c*(3^(n+1+a)*q+1))
    (p : pase (j+n) (w+n+(c+a-v)) u x Y) :
    e=3^c ∧ Y+1=3^(n+1+a+(c-v))*q := by
  let g:=c+a-v
  let Q:=3^(n+g)*(3*q)
  have r : 3^(n+1+a+(c-v))*q=Q := by
    unfold Q g
    rw [show n+1+a+(c-v)=n+(c+a-v)+1 by omega,Nat.pow_succ,Nat.mul_assoc]
  have t : 3^c*(3^(n+1+a)*q)=3^v*Q := by
    rw [←r,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add]
    rw [show c+(n+1+a)=v+(n+1+a+(c-v)) by omega]
  rw [Nat.mul_add (3^c),Nat.mul_one,t] at f
  have b:=Nat.pow_pos (n:=v) (by decide : 0<3)
  have d : 3^v*3^g=3^(c+a) := by
    rw [←Nat.pow_add, show v+g=c+a by unfold g; omega]
  have Z : Y+1≤Q := by
    apply Nat.le_of_not_gt
    intro h
    obtain ⟨D,z⟩:=Nat.exists_eq_add_of_le (show Q≤Y by omega)
    have i : 3^v*(Y+1) ≤ 3^v*(Q+3^g) := by
      rw [Nat.mul_add (3^v) Q,d]
      have :=Nat.pow_le_pow_right (by decide : 0<3) (show c≤c+a by omega)
      omega
    have rD : D<3^g := by
      have :=Nat.le_of_mul_le_mul_left i b
      omega
    rw [z] at p
    exact FrentePositivo.evita alto (dieciseis hu) pares largo pos rD p
  have t' := Nat.mul_le_mul_left (3^v) Z
  have s' : Q≤Y+1 := Nat.le_of_mul_le_mul_left (by omega) b
  rw [r]
  omega

/-- Antes de la salida, los índices 0, 1, 2 designan L, D, R. -/
def fila (j w n u x q i : Nat) : Prop :=
  ∃ Y, Y+1=3^(n+1+i)*q ∧ pase (j+n) (w+n+i) u x Y

structure Margen (j w n s u : Nat) : Prop where
  alto : 2^j≤3^w
  tritos : u≤16
  pares : j+9≤w+s
  largo : 2^(n+s)≤3^n
  pos : 0<n
  reloj : 2^(j+n)<3^(w+n-1)

/-- Cualquier pase al término de la palabra tendría que provenir
    de una de dos filas contiguas antes de la salida. -/
theorem reduce {j w n s u x c k a q Z : Nat}
    (m : Margen j w n s u) (h : k+1≤c)
    (f : 2^(k+2)*(Z+1)=3^c*(3^(n+1+a)*q+1))
    (p : pase (j+n+(k+2)) (w+n+(c+a)) u x Z) :
    c=k+1 ∧ (fila j w n u x q a ∨ fila j w n u x q (a+1)) := by
  obtain ⟨d,y,r,b,t⟩:=p
  have wn : 0<w+n := by have :=m.pos; omega
  have l : k+2<d := by
    have g:=Nat.lt_of_lt_of_le m.reloj
      (Nat.pow_le_pow_right (by decide : 0<3) (show w+n-1≤w+n+(c+a)-(k+2) by omega))
    apply FinDeRacha.minimo (n:=k+2) (x:=x) (y:=y) g
    rw [Nat.sub_add_cancel (by omega)]
    exact t
  obtain ⟨i,e⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  rw [Nat.add_comm] at e
  subst d
  rw [IntervaloVisita.suma] at b t
  rw [sumar] at r
  let Y:=iterar i y
  let v:=peso (k+2) Y
  obtain ⟨E,eq,le,fin⟩:=error (k+1) Y
  change iterar (k+2) Y=Z at r
  rw [r,f] at eq
  have le':=Nat.le_trans le (Nat.pow_le_pow_right (by decide : 0<3) h)
  have limite (d : E=3^c) : c=k+1 ∧ (v=k+1 ∨ v+1=k+1) := by
    have hh : c≤k+1 := by
      apply Nat.le_of_not_gt
      intro q0
      have :=Nat.pow_lt_pow_right (by decide : 1<3) q0
      omega
    have e' : c=k+1 := by omega
    exact ⟨e',fin (by rw [d,e'])⟩
  have vc : v≤c := by
    apply alinea (Y:=Y) (Q:=3^(n+a)*q) le' (fun e0 => by have :=limite e0; omega)
    rw [show n+1+a=n+a+1 by omega,Nat.pow_succ',Nat.mul_assoc] at eq
    exact eq.symm
  have p' : pase (j+n) (w+n+(c+a-v)) u x Y := by
    refine ⟨i,y,rfl,?_,?_⟩
    · change peso i y+v≤_ at b
      omega
    apply (precio_mas (m:=k+2) (b:=v)).mp
    rw [show w+n+(c+a-v)+v=w+n+(c+a) by omega]
    exact t
  obtain ⟨top,g⟩:=recoge m.alto m.tritos m.pares m.largo m.pos vc le' eq.symm p'
  obtain ⟨r0,f0⟩:=limite top
  refine ⟨r0,?_⟩
  rcases f0 with H|H
  · left
    rw [show c+a-v=a by omega] at p'
    exact ⟨Y,by rwa [show c-v=0 by omega,Nat.add_zero] at g,p'⟩
  right
  rw [show c+a-v=a+1 by omega] at p'
  exact ⟨Y,by rwa [show c-v=1 by omega,Nat.add_assoc (n+1) a 1] at g,p'⟩

theorem unos {k Z : Nat} (p : peso k Z=k) :
    2^k*(iterar k Z+1)=3^k*(Z+1) := by
  induction k generalizing Z with
  | zero => simp [iterar]
  | succ k ih =>
    rw [peso] at p
    have :=UltimoImpar.tope k (T Z)
    have g : 2*(T Z+1)=3*(Z+1) := by unfold T; split <;> omega
    rw [iterar,@Nat.pow_succ' 2 k,Nat.mul_assoc,ih (by omega),Nat.mul_left_comm 2,g,
        Nat.pow_succ 3,Nat.mul_assoc]

theorem forma {n q V k a : Nat} (z : V+1=3^(n+2)*q)
    (p : V%2=0) (b : T V%2=a) (l : peso k (T (T V))=k) :
    2^(k+2)*(iterar k (T (T V))+1)=3^(k+1)*(3^(n+1+a)*q+1) := by
  have v : 2*T V=V := by unfold T; split <;> omega
  have g : 4*(T (T V)+1)=3*(3^(n+1+a)*q+1) := by
    rcases Nat.mod_two_eq_zero_or_one (T V) with r|r
    · rw [←b,r,Nat.add_zero (n+1)]
      rw [@Nat.pow_succ' 3 (n+1),Nat.mul_assoc] at z
      have h : 2*T (T V)=T V := by generalize T V=U at r ⊢; unfold T; split <;> omega
      omega
    rw [←b,r,←z]
    have h : 2*T (T V)=3*T V+1 := by generalize T V=U at r ⊢; unfold T; split <;> omega
    omega
  rw [Nat.pow_add 2 k 2,Nat.mul_right_comm,unos l,Nat.mul_assoc,
      show 2^2=4 by decide,Nat.mul_comm _ 4,g,Nat.pow_succ 3,Nat.mul_assoc]

theorem dos {i k C Q : Nat} (h : 2^i*(C+1)=3^(k+1)*Q) : C%3=2 := by
  have r : 3∣2^i*(C+1) := by
    rw [h,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have :=Nat.Coprime.dvd_of_dvd_mul_left
    (Nat.Coprime.pow_right i (by decide : Nat.Coprime 3 2)) r
  omega

def faltaDR (j w u x Z : Nat) : Prop :=
  ¬pase j w u x Z ∧ ¬pase j (w+1) u x (derecha Z)

theorem faltaDR.abierta {j w u x Z : Nat} (a : faltaDR j w u x Z) :
    ¬cierre j w u x Z := by
  rintro (h|h)
  · exact a.1 h
  exact a.2 h.2

/-- Se impide D por ausencia de las filas a y a+1.
    La ausencia de R a la salida no necesita ese supuesto. -/
theorem salida {j w n s u x a q V k : Nat} (m : Margen j w n s u)
    (z : V+1=3^(n+2)*q) (p : V%2=0) (b : T V%2=a)
    (l : peso k (T (T V))=k)
    (r : ¬fila j w n u x q a) (r' : ¬fila j w n u x q (a+1)) :
    faltaDR (j+n+(k+2)) (w+n+1+(k+a)) u x (iterar k (T (T V))) := by
  have f:=forma z p b l
  let C:=iterar k (T (T V))
  constructor
  · intro t
    rw [show w+n+1+(k+a)=w+n+(k+1+a) by omega] at t
    exact ((reduce m (Nat.le_refl _) f t).2.elim r r')
  intro t
  have g : derecha C+1=3*(C+1) := by
    have d : C%3=2 := dos f
    unfold derecha
    omega
  have e : 2^(k+2)*(derecha C+1)=3^(k+2)*(3^(n+1+a)*q+1) := by
    unfold C at *
    rw [g,Nat.mul_left_comm,f,@Nat.pow_succ' 3 (k+1),Nat.mul_assoc]
  rw [show w+n+1+(k+a)+1=w+n+(k+2+a) by omega] at t
  have :=(reduce m (by omega) e t).1
  omega

#print axioms error
#print axioms reduce
#print axioms salida

def hueco (J W u x V a : Nat) : Prop :=
  ¬pase J W u x V ∧ (a=0 → ¬pase J (W-1) u x (izquierda V)) ∧
  (a=1 → ¬pase J (W+1) u x (derecha V))

theorem elige {J W u x V : Nat} (h : ¬cierre J W u x V) :
    ∃ a<2, hueco J W u x V a := by
  have d : ¬pase J W u x V := fun p => h (Or.inl p)
  by_cases r : pase J (W+1) u x (derecha V)
  · exact ⟨0,by decide,d,fun _ l => h (Or.inr ⟨l,r⟩),by simp⟩
  exact ⟨1,by decide,d,by simp,fun _ => r⟩

theorem hueco.subir {J W u x V a : Nat} (h : hueco J W u x V a)
    (hw : 0<W) (t : Nat) :
    hueco J W u (x+2^J*(3^u*t)) (V+3^(W+u)*t) a := by
  have e : 3^(W+u)*t=3*(3^(W-1+u)*t) := by
    rw [show W+u=W-1+u+1 by omega,@Nat.pow_succ' 3 (W-1+u),Nat.mul_assoc]
  have l : izquierda (V+3^(W+u)*t)=izquierda V+3^(W-1+u)*t := by
    unfold izquierda
    rw [e]
    omega
  have r : derecha (V+3^(W+u)*t)=derecha V+3^(W+1+u)*t := by
    unfold derecha
    rw [show W+1+u=W+u+1 by omega,@Nat.pow_succ' 3 (W+u),Nat.mul_assoc,e]
    omega
  unfold hueco
  rw [l,r,PrecioLibre.clase,PrecioLibre.clase,PrecioLibre.clase]
  exact h

theorem dos_filas {j w n u x a V q : Nat}
    (h : hueco (j+n) (w+n+1) u x V a) (ha : a<2) (z : V+1=3^(n+2)*q) :
    ¬fila j w n u x q a ∧ ¬fila j w n u x q (a+1) := by
  have d : ¬fila j w n u x q 1 := by
    rintro ⟨Y,f,p⟩
    change Y+1=3^(n+2)*q at f
    rw [show Y=V by omega] at p
    exact h.1 p
  by_cases g : a=0
  · subst a
    refine ⟨?_,d⟩
    rintro ⟨Y,f,p⟩
    rw [@Nat.pow_succ' 3 (n+1),Nat.mul_assoc] at z
    change Y+1=3^(n+1)*q at f
    change pase (j+n) (w+n) u x Y at p
    rw [show Y=izquierda V by unfold izquierda; omega] at p
    exact h.2.1 rfl p
  have g' : a=1 := by omega
  subst a
  refine ⟨d,?_⟩
  rintro ⟨Y,f,p⟩
  rw [show n+1+(1+1)=n+2+1 by omega,@Nat.pow_succ' 3 (n+2),Nat.mul_assoc,←z] at f
  rw [@Nat.pow_succ' 3 (n+1),Nat.mul_assoc] at z
  rw [show Y=derecha V by unfold derecha; omega] at p
  exact h.2.2 rfl p

theorem paso {j w n s u x V a k : Nat} (m : Margen j w n s u)
    (z : 3^(n+2)∣V+1) (p : V%2=0) (b : T V%2=a)
    (l : peso k (T (T V))=k)
    (h : hueco (j+n) (w+n+1) u x V a) :
    faltaDR (j+n+(k+2)) (w+n+1+(k+a)) u x (iterar k (T (T V))) := by
  obtain ⟨q,e⟩:=z
  obtain ⟨r,t⟩:=dos_filas h (by omega) e
  exact salida m e p b l r t

#print axioms hueco.subir
#print axioms paso
end CodexBSalidas
