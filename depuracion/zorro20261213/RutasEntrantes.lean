/- Las rutas de llegada para las clases divisibles por tres.
   Sirven también para la penúltima posición de las rutas terminadas en D. -/
import OptimoEntrante
namespace RutasEntrantes
open VecinasPrefijo TerminalesHuella PesoFlechas SeisEntrante OptimoEntrante
open ListaTerminales

def Sello (y : Nat) := y%2=1 ∧ ∃ F, FinImpar y F ∧ F%4=3
def RutaHasta (y k : Nat) := ∃ n, I (18*n+13) 1=I y k
def precioCero (y : Nat) :=
  if y%9=6 then 2 else
  if y%9=3 ∨ y%27=18 then 3 else
  if y%27=9 ∨ y%81=54 then 4 else 5

variable {t y k : Nat}

theorem sello (g : 1<t) (h : Terminal t) : Sello t := by
  obtain ⟨a,b⟩ := ((clase (by omega)).mp h).resolve_left (by omega)
  exact ⟨by omega,b⟩

theorem viaV (a : y%3≠2) (h : Sello y) (i : Nat) : I (2*y+1) i=I y (i+1) := by
  obtain ⟨o,F,⟨r,v,b,z,p⟩,u⟩ := h
  have f : FinImpar (2*y+1) (3*F) := ⟨r+1,v,by rw [Nat.pow_succ',Nat.mul_assoc]; omega,
    z,by rw [Nat.pow_succ',Nat.mul_assoc,p]⟩
  have d : Baja (2*y+1) ((2*y+1)/2) :=
    Or.inr (Or.inr (Or.inr ⟨by omega,by omega,rfl,_,f,by omega⟩))
  rw [im (by omega) (by omega) (by omega) d,show (2*y+1)/2=y by omega]

theorem termina (r : RutaHasta t k) (g : 1<t) (h : Terminal t) : Entrada t k := by
  obtain ⟨n,y⟩ := r
  obtain ⟨s,b,f⟩ := fuente n
  have p := Paso.real (U:=libre) 0 trivial f
  rw [y,(fin (by omega) h _).1] at p
  exact ⟨s,b,f.2,p⟩

theorem ruta (z : y%3=0) (h : Sello y) (b : precioCero y≠5) :
    RutaHasta y (precioCero y) := by
  have o := h.1
  unfold precioCero at *
  split
  · refine ⟨(2*y+1)/18,?_⟩
    rw [show 18*((2*y+1)/18)+13=2*y+1 by omega,viaV (by omega) h]
  split
  · rename_i v
    rcases v with v|v
    · refine ⟨(4*y+1)/18,?_⟩
      rw [show 18*((4*y+1)/18)+13=4*y+1 by omega,dpr (by omega) o]
    refine ⟨(8*y+3)/54,?_⟩
    rw [idoble (b:=2*y+1) (by omega) (by omega) (by omega) (by omega),viaV (by omega) h]
  split
  · rename_i v
    rcases v with v|v
    · refine ⟨(16*y+3)/54,?_⟩
      rw [idoble (b:=4*y+1) (by omega) (by omega) (by omega) (by omega),dpr (by omega) o]
    refine ⟨(32*y+9)/162,?_⟩
    rw [idoble (b:=(8*y+3)/3) (by omega) (by omega) (by omega) (by omega),
        idoble (b:=2*y+1) (by omega) (by omega) (by omega) (by omega),viaV (by omega) h]
  simp_all

theorem multiplo (z : t%3=0) (g : 1<t) (h : Terminal t) :
    Entrada t (precioCero t) := by
  by_cases b : precioCero t=5
  · have a := (SeisEntrante.entrada g h 0).resolve_right (by omega)
    rw [b]
    exact termina ⟨4*t/3,a.2.trans (fin (by omega) h 5).1.symm⟩ g h
  exact termina (ruta z (sello g h) b) g h

theorem previo (g : 1<t) (h : Terminal t) (z : t%9=7) :
    let y := (4*t-1)/3
    Sello y ∧ y%3=0 ∧ ∀ i, I y i=I t (i+1) := by
  have a : t%4=3 := by
    obtain ⟨c,_⟩ := ((clase (by omega)).mp h).resolve_left (by omega)
    omega
  dsimp only
  refine ⟨⟨by omega,3*(((4*t-1)/3+1)/2),⟨1,_,by omega,by omega,rfl⟩,by omega⟩,
    by omega,fun i => ?_⟩
  exact idoble (by omega) (by omega) (by omega) (by omega) i

end RutasEntrantes
#print axioms RutasEntrantes.ruta
#print axioms RutasEntrantes.multiplo
#print axioms RutasEntrantes.previo
