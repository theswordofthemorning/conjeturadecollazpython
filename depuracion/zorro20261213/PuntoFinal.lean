/- En la fecha límite se lee el último terminal. El final 1 deja
   como valor ordinario 1 o 5. Los demás dejan la previa de su fuente. -/
import PrefijoExacto
namespace PlazoHojas
open Salidas VecinasPrefijo TerminalesHuella InversaHuellas TrasladoBajadas
open SelectorFinal (Vertical ult)
open VisitaFuente (Previa Z)
variable {a b x s t n i j H F : Nat}

def Fondo (a : Nat) := a=1 ∨ a=5
def Punto (s a : Nat) := (s=1 ∧ Fondo a) ∨ ∃ n, FuenteTerminal.Fuente n s ∧ Previa n a

theorem puente (v : b%4=2) : T (T (T (2*b+1)))=T (T b) := by
  rw [Salidas.paso (x:=2*b+1) (3*b+2) (by omega),
    Salidas.paso (x:=3*b+2) ((3*b+2)/2) (by omega),
    Salidas.paso (x:=b) (b/2) (by omega)]
  unfold T; split <;> split <;> omega

theorem verticalFondo (g : 1<b) (u : b%2=1) (f : FinImpar b F) (m : F%4=3)
    (h : Fondo (iterar i b)) : Fondo (iterar (i+1) (2*b+1)) := by
  induction i using Nat.strongRecOn generalizing b with
  | ind i ih =>
    cases i with
    | zero =>
      change Fondo b at h
      unfold Fondo at h
      rw [show b=5 by omega] at f
      have p : FinImpar 5 9 := ⟨1,3,by decide,by decide,by decide⟩
      have := unico f p
      omega
    | succ i =>
      rw [abrir] at h
      have y : T (2*b+1)=2*T b+1 := by unfold T; split <;> split <;> omega
      rw [abrir,y]
      have q := finSiguiente u f
      by_cases w : T b%2=1
      · exact ih i (by omega) (by unfold T; split <;> omega) w q h
      have z : FinImpar (T b) (T b+1) := ⟨0,T b+1,by simp,by omega,by simp⟩
      have := unico q z
      have v : T b%4=2 := by omega
      have e : T b=(3*b+1)/2 := Salidas.paso _ (by omega)
      match i with
      | 0 =>
        change Fondo (T b) at h
        unfold Fondo at h; omega
      | 1 =>
        change Fondo (T (T b)) at h
        rw [Salidas.paso (x:=T b) (T b/2) (by omega)] at h
        unfold Fondo at h; omega
      | i+2 =>
        rw [abrir,abrir,abrir,puente v]
        rw [abrir,abrir] at h
        exact h

theorem punto (g : 0<a) : Punto (ult a) (iterar (limite a) a) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases v : a=1
    · subst a
      rw [ult,if_pos (by omega),limite,if_pos (by omega)]
      exact .inl ⟨rfl,.inl rfl⟩
    by_cases h : a%2=0
    · have u : T a=a/2 := Salidas.paso _ (by omega)
      rw [par g h,abrir,u,SelectorFinal.par h]
      exact ih _ (by omega) (by omega)
    by_cases p : a%4=1
    · have u : T (T a)=(3*a+1)/4 := by unfold T; split <;> split <;> omega
      rw [doble (by omega) p,abrir,abrir,u,SelectorFinal.doble p]
      exact ih _ (by omega) (by omega)
    by_cases w : Vertical a
    · let b := a/2
      have e : a=2*b+1 := by unfold b; omega
      have q : b%2=1 := by omega
      have l := ih b (by omega) (by omega)
      rw [e] at w ⊢
      rw [vertical q w,SelectorFinal.vertical q w]
      obtain ⟨F,f,m⟩ := mitad.mp w
      rcases l with ⟨y,r⟩|⟨n,u,o⟩
      · refine .inl ⟨y,?_⟩
        by_cases j : b=1
        · rw [j,limite,if_pos (by omega)]
          exact .inr (by decide)
        exact verticalFondo (by omega) q f m r
      exact .inr ⟨n,u,(todas f m).mpr o⟩
    have r : a%4=3 := by omega
    obtain ⟨F,f,o⟩ := VecinasPrefijo.existe a
    have m : F%4=3 := by
      have l : F%4≠1 := fun u => w ⟨_,f,u⟩
      omega
    have l := SelectorFinal.hoja g
    have b := FuenteTerminal.mantener r f m l
    obtain ⟨n,y⟩ := FuenteTerminal.corresponde (SelectorFinal.positivoUlt g) l.2
      (by have := b.2; omega)
    have t := unico (FuenteTerminal.valor y).1 b.1
    obtain ⟨k,u,d,c,z⟩ := f
    rw [tres r w,valor d c]
    exact .inr ⟨n,y,(VisitaFuente.primeraRacha d (show 3^k*u=36*n+27 by omega)).1⟩

end PlazoHojas
#print axioms PlazoHojas.verticalFondo
#print axioms PlazoHojas.punto
