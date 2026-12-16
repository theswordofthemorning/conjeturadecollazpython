/- El origen elegido con la misma hoja adelanta el primer regreso. -/
import EtiquetasArcoY
namespace SustituirY
open GiroY RelojFuente IndiceTerminal FuenteTerminal TerminalesHuella
open RetornoElegido VecinasPrefijo InduccionImpares

def izquierda (c n : Nat) := if c=0 then (9*n+2)/2 else 9*n/8
def marca (c n : Nat) := if c=0 then 3*izquierda c n else 6*izquierda c n+1
def adelanto (c : Nat) := 1+2*c

variable {e c n m s v t H : Nat}

theorem reloj (g : Giro e c n m) : Reloj (marca c n) (3*m) (e+1) := by
  have x := ocho g
  obtain ⟨p,v,u,k⟩ := g
  refine ⟨v,?_,GiroY.impar u,?_⟩
  · rw [show e+4+c=(1+c)+(e+1+2) by omega,Nat.pow_add,Nat.mul_assoc] at k
    unfold marca izquierda
    rcases (show c=0 ∨ c=1 by omega) with rfl|rfl <;> simp <;> omega
  rw [show e+1+2=3+e by omega,Nat.pow_add,Nat.mul_assoc,← u.1]
  omega

theorem fuente (g : Giro e c n m) :
    Fuente (3*m) (marca c n) ∧ Indice (marca c n) (izquierda c n) := by
  have o := ocho g
  have z : 1<marca c n ∧ ((marca c n)%12=3 ∨ (marca c n)%12=7) := by
    unfold marca izquierda;split <;> omega
  obtain ⟨v,h,k,q⟩ := reloj g
  have f : FinImpar (marca c n) (36*(3*m)+27) := ⟨_,v,h,k,q⟩
  have y : Terminal (marca c n) :=
    (clase (by omega : 0<marca c n)).mpr (Or.inr ⟨z.2,_,f,by omega⟩)
  obtain ⟨b,r⟩ := hay (show 0<16*(3*m)+11 by omega)
  have w : Fuente (3*m) b := r
  have a := mismoValor y r.2 f (FuenteTerminal.valor w).1
  refine ⟨by rwa [a],by omega,y,?_⟩
  unfold marca;split <;> omega

theorem codigo (g : Giro e c n m) :
    Elegido (2*izquierda c n) ∧ InduccionImpares.codigo (izquierda c n)=2*izquierda c n := by
  have o := ocho g
  have h : Clases (izquierda c n) :=
    (dominio _).mp ⟨_,by unfold marca izquierda;split <;> omega,(fuente g).2⟩
  have u : InduccionImpares.codigo (izquierda c n)=2*izquierda c n := by
    unfold InduccionImpares.codigo izquierda;split <;> split <;> omega
  exact ⟨(clasificacion _).mpr ⟨_,Or.inr h,u⟩,u⟩

theorem primer (g : Giro e c n m) :
    Primero (izquierda c n) (3*(3*m)+2) (e+6+c-adelanto c) := by
  have h := (fuente g).2
  have p := g.1
  rcases fechas h (reloj g) with ⟨k,y⟩|⟨k,y⟩
  · rw [show e+6+c-adelanto c=e+1+4 by unfold adelanto;unfold marca at k;split at k <;> omega]
    exact y
  rw [show e+6+c-adelanto c=e+1+3 by unfold adelanto;unfold marca at k;split at k <;> omega]
  exact y

theorem igualdad (g : Giro e c n m) (h : e+6+c≤H) :
    Hojas H (81*n+20) t ↔ Hojas (H-adelanto c) (9*izquierda c n+2) t := by
  obtain ⟨p,q⟩ := fuente g
  have k := g.1
  rw [EtiquetasArcoY.despues g p h,EtiquetasRegreso.despues q (reloj g) p
    (primer g) (by unfold adelanto;omega),
    show H-adelanto c-(e+6+c-adelanto c)=H-(e+6+c) by unfold adelanto;omega,
    show 27*(3*m)+20=81*m+20 by omega]

theorem incluye (g : Giro e c n m) (h : e+6+c≤H) (p : Hojas H (81*n+20) t) :
    Hojas H (9*izquierda c n+2) t := by
  obtain ⟨i,r,u⟩ := (igualdad g h).mp p
  exact ⟨i,by omega,u⟩

end SustituirY
#print axioms SustituirY.reloj
#print axioms SustituirY.fuente
#print axioms SustituirY.codigo
#print axioms SustituirY.primer
#print axioms SustituirY.igualdad
#print axioms SustituirY.incluye
