/- Antes de E+3 hay una sola etiqueta. En esa fecha el contacto con
   el destino está asegurado, aunque falten pasos para el regreso. -/
import SustituirY
namespace FechaGiroY
open GiroY TerminalesHuella RelojFuente FechasTerminales
open EtiquetasRegreso HojasFuente SustituirY Salidas VecinasPrefijo

variable {e c n m H i t : Nat}

theorem previa (g : Giro e c n m) (u : i<e+3) (h : Hoja (iterar i (81*n+20)) t) :
    t=marca c n := by
  obtain ⟨a,r,y,f⟩ := InicioArcoY.preparar g
  have q := (fuente g).1
  match i with
  | 0 => exact (InicioArcoY.inicial g q).mp h
  | 1 =>
    have k : Baja (81*n+20) (iterar 1 (81*n+20)) := by
      change Baja _ (T _)
      exact Or.inl ⟨by omega,by unfold T;split <;> omega⟩
    exact (InicioArcoY.inicial g q).mp (FechasTerminales.paso k h)
  | j+2 =>
    have k : iterar 2 (81*n+20)=a := by
      change T (T _)=_
      unfold T;split <;> split <;> omega
    rw [Nat.add_comm j 2,sumar,k] at h
    have z := RelojFuente.fecha f (show j≤e+1 by omega)
    rw [show e+1-j=e-j+1 by omega] at z
    exact primera q z h

theorem contacto (g : Giro e c n m) :
    Hoja (iterar (e+3) (81*n+20)) t ↔ t=marca c n ∨ Hoja (54*m+13) t := by
  obtain ⟨a,r,y,f⟩ := InicioArcoY.preparar g
  have k : iterar 2 (81*n+20)=a := by
    change T (T _)=_
    unfold T;split <;> split <;> omega
  have z := RelojFuente.fecha f (Nat.le_refl _)
  rw [Nat.sub_self] at z
  rw [show e+3=2+(e+1) by omega,sumar,k,HojasFuente.union (fuente g).1 z,
      show 18*(3*m)+13=54*m+13 by omega]

theorem puente (g : Giro e c n m) (u : e+3≤H) :
    ∃ s, Hojas H (81*n+20) s ∧ Hoja (81*m+20) s := by
  obtain ⟨s,p⟩ := hay (show 0<54*m+13 by omega)
  have j := FechasTerminales.impar (by omega : (54*m+13)%2=1)
  rw [show T (54*m+13)=81*m+20 by unfold T;split <;> omega] at j
  exact ⟨s,⟨_,u,(contacto g).mpr (Or.inr p)⟩,FechasTerminales.paso j p⟩

theorem caben (g : Giro e c n m) (p : Hojas H (81*n+20) t) :
    Hojas H (9*izquierda c n+2) t := by
  by_cases h : e+6+c≤H
  · exact incluye g h p
  obtain ⟨f,q⟩ := fuente g
  have ini : Hojas H (9*izquierda c n+2) (marca c n) :=
    ⟨0,Nat.zero_le _,IndiceTerminal.contiene q⟩
  have fin : t=marca c n ∨ Hoja (81*m+20) t := by
    obtain ⟨i,r,v⟩ := p
    exact (EtiquetasArcoY.regreso g f).mp ⟨i,by omega,v⟩
  rcases fin with k|k
  · rwa [k]
  by_cases b : e+3≤H
  case neg =>
    obtain ⟨i,j,r⟩ := p
    rwa [previa g (by omega : i<e+3) r]
  have z := g.1
  rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
  · have j := EtiquetasRegreso.dos (t:=t) (H:=e+1+1) q (reloj g) f
      (by unfold marca; simp) (by omega) (by omega)
    rw [show 27*(3*m)+20=81*m+20 by omega] at j
    obtain ⟨i,l,r⟩ := j.mpr (Or.inr k)
    exact ⟨i,by omega,r⟩
  by_cases j : e+4≤H
  · rw [EtiquetasRegreso.despues q (reloj g) f (primer g) (by unfold adelanto;omega),
        show 27*(3*m)+20=81*m+20 by omega]
    exact Or.inr ⟨0,Nat.zero_le _,k⟩
  obtain ⟨i,l,r⟩ := p
  by_cases v : i<e+3
  · rwa [previa g v r]
  rw [show i=e+3 by omega] at r
  rw [EtiquetasRegreso.una q (reloj g) f (by unfold marca; simp) (by omega) (by omega),
      show 18*(3*m)+13=54*m+13 by omega]
  exact (contacto g).mp r

end FechaGiroY
#print axioms FechaGiroY.previa
#print axioms FechaGiroY.contacto
#print axioms FechaGiroY.puente
#print axioms FechaGiroY.caben
