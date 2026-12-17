/- S(a) se recupera por visitas físicas en un intervalo explícito.
   No se presupone ni la llegada ni la ausencia de ciclos. -/
import TodasLasPrevias
namespace PlazoHojas
open Salidas VecinasPrefijo TerminalesHuella InversaHuellas FuenteTerminal
open SelectorFinal (Vertical)
open VisitaFuente (Previa Z)
variable {a b x s t n i j H : Nat}

def Ventana (a n : Nat) := ∃ i, i≤limite a ∧ Previa n (iterar i a)

theorem subir (g : 0<a) (p : Baja a b) (h : Ventana b n) : Ventana a n := by
  obtain ⟨i,w,v⟩ := h
  rcases p with ⟨u,rfl⟩|⟨l,u,f⟩|⟨u,f⟩|⟨_,u,e,o⟩
  · have y : T a=a/2 := Salidas.paso _ (by omega)
    exact ⟨i+1,by rw [par g u,y]; omega,by rw [abrir,y]; exact v⟩
  · have y : T a=2*b := Salidas.paso _ (by omega)
    have z : T (2*b)=b := Salidas.paso _ (by omega)
    refine ⟨i+2,?_,by rw [abrir,abrir,y,z]; exact v⟩
    rw [doble l u,show (3*a+1)/4=b by omega]
    omega
  · cases i with
    | zero => exact False.elim (VisitaFuente.imparLibre (by omega : b%2=1) _ v)
    | succ i =>
      have y : T b=a := Salidas.paso _ (by omega)
      have q := avanza (by omega : 0<b)
      rw [y] at q
      rw [abrir,y] at v
      exact ⟨i,by omega,v⟩
  have z : a=2*b+1 := by omega
  subst a
  have k := cotaV (b:=b) o
  obtain ⟨F,h,m⟩ := mitad.mp o
  exact ⟨i+1,by omega,(todas h m).mpr v⟩

theorem terminal (p : Fuente n s) : Ventana s n := by
  obtain ⟨⟨k,u,e,g,q⟩,r⟩ := FuenteTerminal.valor p
  have w : ¬Vertical s := fun v => p.2 _ (.inr (.inr (.inr ⟨by omega,by omega,rfl,v⟩)))
  exact ⟨k,by rw [tres r w,valor e g]; omega,(VisitaFuente.primeraRacha e q.symm).1⟩

theorem necesaria (g : 0<a) (p : Fuente n s) (w : Hoja a s) : Ventana a n := by
  obtain ⟨⟨_,v⟩,term⟩ := w
  have y := terminal p
  clear p term
  induction v with
  | fin => exact y
  | paso q _ ih => exact subir g q (ih (menor g q).1 y)

theorem suficiente (g : 0<a) (p : Fuente n s) (w : Ventana a n) : Hoja a s := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    obtain ⟨i,v,q⟩ := w
    by_cases u : a=1
    · rw [limite,if_pos (by omega)] at v
      rw [show i=0 by omega] at q
      exact False.elim (VisitaFuente.imparLibre (by omega : a%2=1) _ q)
    by_cases h : a%2=0
    · cases i with
      | zero => exact VisitaFuente.recupera p q
      | succ i =>
        rw [par g h] at v
        rw [abrir] at q
        have y : Baja a (T a) := .inl ⟨h,Salidas.paso _ (by omega)⟩
        obtain ⟨b,t,_⟩ := menor g y
        exact FechasTerminales.paso y (ih _ t b ⟨i,by omega,q⟩)
    by_cases f : a%4=1
    · match i with
      | 0 => exact VisitaFuente.recupera p q
      | 1 =>
        have l : VisitaFuente.Primera a n 1 :=
          VisitaFuente.adelanta.mpr ⟨VisitaFuente.imparLibre (by omega),VisitaFuente.cero.mpr q⟩
        exact VisitaFuente.primera g l p
      | i+2 =>
        have y : Baja a ((3*a+1)/4) := .inr (.inl ⟨by omega,f,by omega⟩)
        obtain ⟨b,t,_⟩ := menor g y
        rw [doble (by omega) f] at v
        have l : T (T a)=(3*a+1)/4 := by unfold T; split <;> split <;> omega
        rw [abrir,abrir,l] at q
        exact FechasTerminales.paso y (ih _ t b ⟨i,by omega,q⟩)
    by_cases z : Vertical a
    · let b := a/2
      have e : a=2*b+1 := by unfold b; omega
      have y : Baja a b := .inr (.inr (.inr ⟨by omega,by omega,rfl,z⟩))
      obtain ⟨l,t,_⟩ := menor g y
      cases i with
      | zero => exact VisitaFuente.recupera p q
      | succ i =>
        rw [e] at v z q
        rw [vertical (by omega : b%2=1) z] at v
        obtain ⟨F,c,m⟩ := mitad.mp z
        exact FechasTerminales.paso y (ih _ t l ⟨i,by omega,(todas c m).mp q⟩)
    obtain ⟨F,⟨k,u,e,o,l⟩,r⟩ := VecinasPrefijo.existe a
    rw [tres (by omega) z,valor e o] at v
    have w : ∀ j, j<k → iterar j a%2=1 := by
      intro j d
      obtain ⟨r,y⟩ := Nat.exists_eq_add_of_le (show j+1≤k by omega)
      have e1 : a+1=2^j*(2*(2^r*u)) := by
        rw [e,y,Nat.add_assoc,Nat.pow_add,Nat.add_comm 1 r,Nat.pow_succ',
          Nat.mul_assoc,Nat.mul_assoc]
      have l := Triangulo.racha j a _ e1
      rw [Nat.mul_left_comm (3^j) 2] at l
      omega
    apply VisitaFuente.primera (i:=i) g _ p
    exact ⟨q,fun j d => VisitaFuente.imparLibre (w j (by omega))⟩

end PlazoHojas
#print axioms PlazoHojas.necesaria
#print axioms PlazoHojas.suficiente
