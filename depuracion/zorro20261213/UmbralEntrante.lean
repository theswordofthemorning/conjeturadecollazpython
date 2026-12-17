/- Las siete ecuaciones son suficientes y disjuntas hasta coste tres. -/
import CapasEntrantes
namespace UmbralEntrante
open VecinasPrefijo TerminalesHuella PesoFlechas FlechaDoble CapasEntrantes
open ListaTerminales FuenteTerminal

variable {n m t x i j k s a b : Nat}

theorem v (g : 1<t) (h : Terminal t) (p : t%3≠2) (q : t%2=1) (i : Nat) :
    I (2*t+1) i=(t,i+1) := by
  rw [im (by omega) (by omega) (by omega) (media g h),
      show (2*t+1)/2=t by omega,(fin (by omega) h _).1]

theorem vd (p : 8*t+1=3*x) (g : t%2=1) (_a : x%3=1) (i : Nat) :
    I x i=I t (i+2) := by
  have y : FinImpar x (9*((x+1)/4)) := ⟨2,(x+1)/4,by omega,by omega,rfl⟩
  have h : Baja x (x/2) :=
    Or.inr (Or.inr (Or.inr ⟨by omega,by omega,rfl,_,y,by omega⟩))
  rw [im (by omega) (by omega) (by omega) h,idoble (b:=t) (by omega) (by omega)
      (by omega) (by omega)]

theorem realiza (w : Segunda n t) (h : Terminal t) (i : Nat) :
    I (18*n+13) i=(t,i+2) := by
  obtain ⟨g,a⟩ := normal w
  have o : t%2=1 := by
    have y := (clase (by omega)).mp h
    rcases y with y|⟨y,_⟩ <;> omega
  let x := (3*(18*n+13)+1)/4
  rcases w with e|⟨e,_⟩|⟨e,_,_⟩|⟨e,_⟩
  · have d : 4*x=3*(18*n+13)+1 := by unfold x; omega
    rw [idoble (by omega) (by omega) (by omega) d,
        idoble (b:=t) (by omega) (by omega) (by omega) (by omega),(fin (by omega) h _).1]
  · have d : 4*x=3*(18*n+13)+1 := by unfold x; omega
    rw [idoble (by omega) (by omega) (by omega) d,parD d (by omega),
        show (18*n+13)/4=t by omega,(fin (by omega) h _).1]
  · rw [idoble (b:=2*t+1) (by omega) (by omega) (by omega) (by omega),v g h a o]
  rw [vd e o (by omega),(fin (by omega) h _).1]

def Corta (n t : Nat) := t=18*n+13 ∨ 4*t=3*(18*n+13)+1 ∨
  2*t+1=18*n+13 ∨ Segunda n t

theorem lista (h : I (18*n+13) i=(t,j)) (p : j≤i+2) : Corta n t ∧ Terminal t := by
  have y := congrArg Prod.snd h
  change i+A (18*n+13)=j at y
  rcases (show j=i ∨ j=i+1 ∨ j=i+2 by omega) with rfl|rfl|rfl
  · obtain ⟨b,z⟩ := justo (by omega) (by omega) h
    exact ⟨Or.inl b.symm,z⟩
  · obtain ⟨z,w⟩ := (reloj _ _ _).mp h
    exact ⟨Or.inr (w.imp_right Or.inl),z⟩
  obtain ⟨w,z⟩ := CapasEntrantes.dos h
  exact ⟨Or.inr (Or.inr (Or.inr w)),z⟩

theorem clasificacion (h : Terminal t) :
    (∃ j, j≤i+2 ∧ I (18*n+13) i=(t,j)) ↔ Corta n t := by
  refine ⟨fun ⟨_,p,e⟩ => (lista e p).1,?_⟩
  rintro (b|b|b|b)
  · subst t
    exact ⟨_,by omega,(fin (by omega) h i).1⟩
  · exact ⟨i+1,by omega,(reloj _ _ _).mpr ⟨h,Or.inl b⟩⟩
  · exact ⟨i+1,by omega,(reloj _ _ _).mpr ⟨h,Or.inr b⟩⟩
  exact ⟨i+2,by omega,realiza b h i⟩

def Ecuaciones (n t : Nat) := t=18*n+13 ∨ 4*t=3*(18*n+13)+1 ∨
  2*t+1=18*n+13 ∨ 16*t=9*(18*n+13)+7 ∨ 4*t+1=18*n+13 ∨
  8*t+3=3*(18*n+13) ∨ 8*t+1=3*(18*n+13)

theorem necesarias (u : Corta n t) : Ecuaciones n t := by
  unfold Corta Segunda at u
  unfold Ecuaciones
  exact u.imp_right fun g => g.imp_right fun f => f.imp_right fun y =>
    y.imp_right fun z => z.imp And.left fun b => b.imp And.left And.left

theorem disjuntas (u : Corta n t) (w : Corta m t) : n=m := by
  have y := necesarias u
  have z := necesarias w
  clear u w
  unfold Ecuaciones at *
  omega

theorem origen (g : 1<s) (h : Terminal s) (a : Paso libre (s,i) (t,j)) (b : j≤i+3) :
    ∃ n, Fuente n s ∧ Corta n t := by
  obtain ⟨n,f⟩ := corresponde (by omega) h (by omega)
  have e := ListaTerminales.unico (Paso.real (U:=libre) i trivial f) a
  exact ⟨n,f,(lista e (by omega)).1⟩

theorem unicoAnterior (g : 1<s) (h : Terminal s) (p : 1<x) (q : Terminal x)
    (u : Paso libre (s,i) (t,j)) (z : j≤i+3)
    (w : Paso libre (x,a) (t,b)) (v : b≤a+3) : s=x := by
  obtain ⟨n,f,c⟩ := origen g h u z
  obtain ⟨m,d,e⟩ := origen p q w v
  rw [disjuntas c e] at f
  exact unica f d

end UmbralEntrante
#print axioms UmbralEntrante.realiza
#print axioms UmbralEntrante.clasificacion
#print axioms UmbralEntrante.disjuntas
#print axioms UmbralEntrante.unicoAnterior
