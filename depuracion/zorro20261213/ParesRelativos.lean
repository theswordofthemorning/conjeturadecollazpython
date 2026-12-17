/- Comparar pares hasta un encuentro, sin pedir un destino común
   prefijado ni la terminación de ninguna órbita. -/
import ProlongacionTotal
namespace ParesRelativos
open Salidas Copa VecinasPrefijo TerminalesHuella FuenteTerminal InversaHuellas

def pares (x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => pares (T x) i + if x%2=0 then 1 else 0

def Ventaja (x y d : Nat) := ∃ i j, iterar i x=iterar j y ∧ pares y j+d≤pares x i
def Repite (x : Nat) := ∃ i j, i<j ∧ iterar i x=iterar j x

variable {a b c i j k l n s t F : Nat}

theorem suma (x i j : Nat) : pares x (i+j)=pares x i+pares (iterar i x) j := by
  induction i generalizing x with
  | zero => simp [pares,iterar]
  | succ i ih =>
    rw [Nat.succ_add,pares,pares,abrir,ih]
    omega

theorem componer (r : Ventaja a b i) (t : Ventaja b c j) : Ventaja a c (i+j) := by
  obtain ⟨m,u,x,g⟩ := r
  obtain ⟨v,h,y,d⟩ := t
  have q := (suma b u v).symm.trans ((congrArg (pares b) (Nat.add_comm u v)).trans (suma b v u))
  refine ⟨m+v,h+u,?_,?_⟩
  · rw [sumar,sumar,x,← y,← sumar,← sumar,Nat.add_comm u v]
  rw [suma,suma,x,← y]
  omega

theorem propia (r : Ventaja a a i) (g : 0<i) : Repite a := by
  obtain ⟨j,k,e,d⟩ := r
  rcases Nat.lt_trichotomy j k with h|h|h
  · exact ⟨j,k,h,e⟩
  · subst k; omega
  exact ⟨k,j,h,e.symm⟩

theorem adelante (x : Nat) : Ventaja x (T x) 0 :=
  ⟨1,0,rfl,by simp [pares]⟩

theorem atras (h : b%2=1) : Ventaja (T b) b 0 :=
  ⟨0,1,rfl,by simp [pares,show b%2≠0 by omega]⟩

theorem parVertical (v : b%4=2) : Ventaja (2*b+1) b 0 := by
  refine ⟨3,2,?_,?_⟩
  · change T (T (T (2*b+1)))=T (T b)
    rw [Salidas.paso (x:=2*b+1) (3*b+2) (by omega),
        Salidas.paso (x:=3*b+2) ((3*b+2)/2) (by omega),
        Salidas.paso (x:=b) (b/2) (by omega)]
    unfold T; split <;> split <;> omega
  simp only [pares,Salidas.paso (x:=2*b+1) (3*b+2) (by omega),
    Salidas.paso (x:=b) (b/2) (by omega)]
  rw [if_neg (show b/2%2≠0 by omega),if_pos (show b%2=0 by omega),
    if_pos (show (3*b+2)%2=0 by omega)]
  omega

theorem vertical (f : FinImpar b F) (m : F%4=3) : Ventaja (2*b+1) b 0 := by
  have fin : ∃ r, iterar r b%2=0 := by
    obtain ⟨r,v,h,_,q⟩ := f
    have := Triangulo.racha _ _ _ h
    exact ⟨r,by omega⟩
  obtain ⟨r,g⟩ := fin
  induction r generalizing b with
  | zero =>
    change b%2=0 at g
    have e : FinImpar b (b+1) := ⟨0,b+1,by simp,by omega,by simp⟩
    have := unico f e
    have v : b%4=2 := by omega
    exact parVertical v
  | succ r ih =>
    by_cases p : b%2=1
    · rw [abrir] at g
      have q := ih (TrasladoBajadas.finSiguiente p f) g
      rw [show 2*T b+1=T (2*b+1) by unfold T; split <;> split <;> omega] at q
      exact componer (adelante _) (componer q (atras p))
    have e : FinImpar b (b+1) := ⟨0,b+1,by simp,by omega,by simp⟩
    have := unico f e
    have v : b%4=2 := by omega
    exact parVertical v

theorem bajada (r : Baja a b) : Ventaja a b 0 := by
  rcases r with ⟨h,p⟩|⟨_,h,p⟩|⟨h,p⟩|⟨_,h,p,w⟩
  · rw [show b=T a by unfold T; split <;> omega]
    exact adelante _
  · have q : T a=2*b := paso _ (by omega)
    have w : T (T a)=b := paso _ (by omega)
    exact ⟨2,0,w,by simp [pares]⟩
  · rw [show a=T b by exact (paso _ (by omega)).symm]
    exact atras (by omega)
  have eq : a=2*b+1 := by omega
  subst a
  obtain ⟨F,f,m⟩ := mitad.mp w
  exact vertical f m

theorem ruta (q : Ruta a b) : Ventaja a b 0 := by
  obtain ⟨n,h⟩ := q
  induction h with
  | fin => exact ⟨0,0,rfl,by omega⟩
  | paso p _ ih => exact componer (bajada p) ih

theorem flecha (f : Fuente n s) (q : Hoja (18*n+13) t) : Ventaja s t 1 := by
  obtain ⟨d,_,w⟩ := TrasladoBajadas.fecha f
  have u : Ventaja s (18*n+13) 1 := by
    have g : T (24*n+17)=2*(18*n+13) := paso _ (by omega)
    refine ⟨d+1+2,0,?_,?_⟩
    · rw [sumar,w]
      change T (T (24*n+17))=18*n+13
      exact paso _ (.inl g)
    rw [suma,w]
    simp only [pares,g,show 2*(18*n+13)%2=0 by omega,if_pos]
    omega
  exact componer u (ruta q.1)

end ParesRelativos
#print axioms ParesRelativos.propia
#print axioms ParesRelativos.componer
#print axioms ParesRelativos.flecha
